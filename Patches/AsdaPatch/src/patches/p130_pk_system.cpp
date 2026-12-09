// ─────────────────────────────────────────────────────────────────────────────
//  P130 — PK SYSTEM (Conquer-style PK, Fault-Isolated Feature)
//  - Kill-Switch: [P130_PkSystem] Enabled=1/0 in patches.ini
//  - Circuit Breaker: auto-disables on repeated SQL/SEH faults
//  - Level 20 Gate: cannot enable PK or kill/attack players below Level 20
//  - Modes: 0=Peace, 1=PK, 2=Capture
//  - Colors: White (<30), Blue (attacker flag 20s), Red (30..99), Black (100+)
//  - Tradeable Loot Drop on Red/Black death (1..3 items, stackable 10..30%)
//  - Client <-> Server Sync: 6750 (Req mode), 6751 (Sync state to sector/all)
//  - Async ODBC persistence to Joy1.dbo.CharPkState
// ─────────────────────────────────────────────────────────────────────────────
#include "Patches.h"
#include "../SrvApi.h"
#include "../Hook.h"
#include "../Log.h"
#include "../Config.h"
#include <windows.h>
#include <sql.h>
#include <sqlext.h>
#include <stdio.h>
#include <string.h>

namespace
{
    const wchar_t* const kSec = L"P130_PkSystem";
    constexpr int   kSlots        = 0x226;       // 550 slots
    constexpr int   kOffUserIndex = 0x174;
    constexpr int   kOffDeadFlag  = 0x4F;
    constexpr int   kOffCurHp     = 0x459;       // 0x453 = MaxHp, 0x459 = CurHp (verified in sub_43C690)
    constexpr int   kOffCombatMode= 0x3E8D2;     // stock duel/ffa/war byte
    constexpr DWORD kCanAttackVa  = 0x00556DB0;  // sub_556DB0(mgr, exec, target, skill)
    constexpr DWORD kCanAttackRes = 0x00556DB6;
    constexpr DWORD kLethalVa     = 0x004CB180;  // sub_4CB180(mgr, reason, victimIdx, ...)
    constexpr DWORD kLethalRes    = 0x004CB189;
    constexpr DWORD kDispJaSite   = 0x0042AE1B;  // ja default in sub_42A9D0 (6 bytes: 0F 87 rel32)
    constexpr DWORD kDispTail     = 0x0042F036;

    constexpr int   kOpPkModeReq  = 6750;        // 0x19AF + 0xAF
    constexpr int   kOpPkSync     = 6751;
    constexpr int   kOpNotice3113 = 3113;

    // 57-byte inventory record offsets (verified against p100_charge_stack.cpp)
    constexpr int   kRecPlate     = 4;
    constexpr int   kRecPosx      = 5;
    constexpr int   kRecAmount    = 9;
    constexpr int   kRecOwner     = 50;

    typedef void* (__thiscall *FnGetUser)(void* mgr, short idx);
    typedef char  (__thiscall *FnIsUserInGame)(void* mgr, short idx);
    typedef BOOL  (__cdecl    *FnIsValidIdx)(short idx);
    typedef int   (__fastcall *FnToClient)(void* tr, void* edx, int op, int len, int userNum, const void* buf, int a6, int a7);
    typedef int   (__fastcall *FnEraseItem)(void* mgr, void* edx, int userNum, int plate, int posx);
    typedef int   (__fastcall *FnWriteItem)(void* mgr, void* edx, int userNum, BYTE* rec, BYTE* src);
    typedef void  (__fastcall *FnSetDeadFlag)(void* mgr, void* edx, short userNum, int flag, const char* reason);
    typedef void  (__fastcall *FnSendCharDead)(void* mgr, void* edx, short userNum, int a2, int a3, int a4);

    const FnGetUser      pGetUser      = (FnGetUser)Srv::kGetUser;
    const FnIsUserInGame pIsInGame     = (FnIsUserInGame)Srv::kIsUserInGame;
    const FnIsValidIdx   pIsValidIdx   = (FnIsValidIdx)Srv::kIsValidUserIdx;
    const FnToClient     pToClient     = (FnToClient)Srv::kSendPacket;
    const FnEraseItem    pEraseItem    = (FnEraseItem)0x004D6540;
    const FnWriteItem    pWriteItem    = (FnWriteItem)0x004D63F0;
    const FnSetDeadFlag  pSetDeadFlag  = (FnSetDeadFlag)0x004CB070;
    const FnSendCharDead pSendCharDead = (FnSendCharDead)0x004CB480;

    // ── Config & Fault Isolation ─────────────────────────────────────────────
    volatile LONG g_enabled    = 0;
    volatile LONG g_circuitOpen= 0;
    volatile LONG g_errCount   = 0;

    int  g_minLevel            = 20;
    int  g_killPoints          = 10;
    int  g_blueSec             = 30;
    int  g_redThreshold        = 30;
    int  g_blackThreshold      = 100;
    int  g_maxDropCount        = 3;
    int  g_stackDropPctMin     = 10;
    int  g_stackDropPctMax     = 30;
    int  g_circuitMaxErrors    = 5;
    wchar_t g_connStr[512]     = L"Driver={ODBC Driver 17 for SQL Server};Server=localhost\\SQLEXPRESS;Database=Joy1;Trusted_Connection=Yes;";

    // ── Per-Slot PK State Cache ──────────────────────────────────────────────
    struct PkSlotState
    {
        bool  loaded;
        bool  syncedOnLoad;
        bool  dirtySync;
        bool  wasDead;
        int   charId;
        int   pkMode;         // 0=Peace, 1=PK, 2=Capture
        int   pkPoints;
        DWORD blueUntilTick;
        DWORD lastDecayTick;
        int   lastAttackerIdx;
        DWORD lastAttackTick;
    };

    PkSlotState      g_slots[kSlots] = {};
    CRITICAL_SECTION g_lock;
    bool             g_lockReady = false;
    DWORD            g_rngState  = 0x9E3779B9u;

    int NextRand(int lo, int hi)
    {
        if (hi <= lo) { return lo; }
        g_rngState = g_rngState * 1664525u + 1013904223u;
        return lo + (int)((g_rngState >> 16) % (DWORD)(hi - lo + 1));
    }

    // ── Hook Trampolines ─────────────────────────────────────────────────────
    DWORD g_origCanAttackTarget = 0;
    bool  g_chainedAfterP42     = false;
    DWORD g_prevDispDefault     = 0x0042F020;

    // ── Async DB Queue ───────────────────────────────────────────────────────
    enum class DbOpType { LoadState, SaveMode, AddPoints, DecayTick };
    struct DbTask
    {
        DbOpType op;
        int      slot;
        int      charId;
        int      arg1;
    };
    constexpr int kQueueCap = 256;
    DbTask           g_queue[kQueueCap];
    int              g_qHead = 0, g_qTail = 0;
    CRITICAL_SECTION g_qLock;
    HANDLE           g_qEvent  = nullptr;
    HANDLE           g_dbThread= nullptr;
    volatile LONG    g_stopDb  = 0;

    void TripCircuitIfNeeded(const wchar_t* reason)
    {
        LONG n = InterlockedIncrement(&g_errCount);
        if (n >= g_circuitMaxErrors && InterlockedCompareExchange(&g_circuitOpen, 1, 0) == 0)
        {
            Log::Line(L"    [P130] CIRCUIT BREAKER OPENED after %ld errors (%s) — PK logic bypassed safely", n, reason ? reason : L"?");
        }
    }

    void ResetErrorCount() { InterlockedExchange(&g_errCount, 0); }

    void EnqueueDbTask(DbOpType op, int slot, int charId, int arg1)
    {
        if (!g_enabled || g_circuitOpen || !g_qEvent) { return; }
        EnterCriticalSection(&g_qLock);
        int next = (g_qTail + 1) % kQueueCap;
        if (next != g_qHead)
        {
            g_queue[g_qTail] = { op, slot, charId, arg1 };
            g_qTail = next;
            SetEvent(g_qEvent);
        }
        LeaveCriticalSection(&g_qLock);
    }

    // ── Network Helpers (Map Thread Only) ────────────────────────────────────
    void SendNoticeToSlot(void* mgr, int userNum, const char* msg)
    {
        if (!mgr || !msg || userNum < 0 || userNum >= kSlots) { return; }
        __try
        {
            void* tr = *(void**)((BYTE*)mgr + 4);
            if (!tr || !pIsInGame(mgr, (short)userNum)) { return; }
            BYTE body[107] = {};
            body[0] = 0;
            body[1] = 0xFF;
            body[2] = 0xC8;
            body[3] = 0x50;
            _snprintf_s((char*)(body + 4), 96, _TRUNCATE, "%s", msg);
            pToClient(tr, nullptr, kOpNotice3113, sizeof(body), userNum, body, 0, 0);
        }
        __except (EXCEPTION_EXECUTE_HANDLER) {}
    }

    void BroadcastPkSync(void* mgr, int subjectSlot)
    {
        if (!mgr || subjectSlot < 0 || subjectSlot >= kSlots || !g_lockReady) { return; }
        DWORD now = GetTickCount();
        BYTE mode = 0;
        int pts = 0;
        WORD blueSec = 0;

        EnterCriticalSection(&g_lock);
        const PkSlotState& s = g_slots[subjectSlot];
        mode = (BYTE)s.pkMode;
        pts  = s.pkPoints;
        if (s.blueUntilTick != 0 && (int)(s.blueUntilTick - now) > 0)
        {
            DWORD remMs = s.blueUntilTick - now;
            blueSec = (WORD)((remMs + 999u) / 1000u);
        }
        LeaveCriticalSection(&g_lock);

        BYTE pkt[11] = {};
        *(int*)(pkt + 0)  = subjectSlot;
        pkt[4]            = mode;
        *(int*)(pkt + 5)  = pts;
        *(WORD*)(pkt + 9) = blueSec;

        __try
        {
            void* tr = *(void**)((BYTE*)mgr + 4);
            if (!tr) { return; }
            for (int u = 0; u < kSlots; ++u)
            {
                if (pIsInGame(mgr, (short)u))
                {
                    pToClient(tr, nullptr, kOpPkSync, sizeof(pkt), u, pkt, 0, 0);
                }
            }
        }
        __except (EXCEPTION_EXECUTE_HANDLER)
        {
            TripCircuitIfNeeded(L"SEH in BroadcastPkSync");
        }
    }

    // ── ODBC Dynamic Loader ──────────────────────────────────────────────────
    struct OdbcApi
    {
        HMODULE mod;
        SQLHENV env;
        SQLHDBC dbc;
        bool    up;
        SQLRETURN (SQL_API *AllocHandle)(SQLSMALLINT, SQLHANDLE, SQLHANDLE*);
        SQLRETURN (SQL_API *FreeHandle)(SQLSMALLINT, SQLHANDLE);
        SQLRETURN (SQL_API *SetEnvAttr)(SQLHANDLE, SQLINTEGER, SQLPOINTER, SQLINTEGER);
        SQLRETURN (SQL_API *SetConnectAttrW)(SQLHDBC, SQLINTEGER, SQLPOINTER, SQLINTEGER);
        SQLRETURN (SQL_API *DriverConnectW)(SQLHDBC, SQLHWND, SQLWCHAR*, SQLSMALLINT, SQLWCHAR*, SQLSMALLINT, SQLSMALLINT*, SQLUSMALLINT);
        SQLRETURN (SQL_API *ExecDirectW)(SQLHSTMT, SQLWCHAR*, SQLINTEGER);
        SQLRETURN (SQL_API *Fetch)(SQLHSTMT);
        SQLRETURN (SQL_API *GetData)(SQLHSTMT, SQLUSMALLINT, SQLSMALLINT, SQLPOINTER, SQLLEN, SQLLEN*);
        SQLRETURN (SQL_API *Disconnect)(SQLHDBC);
    } g_db = {};

    bool EnsureDbLoaded()
    {
        if (g_db.mod) { return g_db.ExecDirectW != nullptr; }
        g_db.mod = LoadLibraryW(L"odbc32.dll");
        if (!g_db.mod) { return false; }
        HMODULE m = g_db.mod;
        *(FARPROC*)&g_db.AllocHandle     = GetProcAddress(m, "SQLAllocHandle");
        *(FARPROC*)&g_db.FreeHandle      = GetProcAddress(m, "SQLFreeHandle");
        *(FARPROC*)&g_db.SetEnvAttr      = GetProcAddress(m, "SQLSetEnvAttr");
        *(FARPROC*)&g_db.SetConnectAttrW = GetProcAddress(m, "SQLSetConnectAttrW");
        *(FARPROC*)&g_db.DriverConnectW  = GetProcAddress(m, "SQLDriverConnectW");
        *(FARPROC*)&g_db.ExecDirectW     = GetProcAddress(m, "SQLExecDirectW");
        *(FARPROC*)&g_db.Fetch           = GetProcAddress(m, "SQLFetch");
        *(FARPROC*)&g_db.GetData         = GetProcAddress(m, "SQLGetData");
        *(FARPROC*)&g_db.Disconnect      = GetProcAddress(m, "SQLDisconnect");
        return g_db.AllocHandle && g_db.FreeHandle && g_db.SetEnvAttr && g_db.DriverConnectW && g_db.ExecDirectW && g_db.Fetch && g_db.GetData;
    }

    void CloseDb()
    {
        if (g_db.dbc) { if (g_db.up && g_db.Disconnect) { g_db.Disconnect(g_db.dbc); } g_db.FreeHandle(SQL_HANDLE_DBC, g_db.dbc); g_db.dbc = nullptr; }
        if (g_db.env) { g_db.FreeHandle(SQL_HANDLE_ENV, g_db.env); g_db.env = nullptr; }
        g_db.up = false;
    }

    bool ConnectDb()
    {
        if (g_db.up) { return true; }
        if (!EnsureDbLoaded()) { return false; }
        CloseDb();
        if (!SQL_SUCCEEDED(g_db.AllocHandle(SQL_HANDLE_ENV, SQL_NULL_HANDLE, &g_db.env))) { return false; }
        g_db.SetEnvAttr(g_db.env, SQL_ATTR_ODBC_VERSION, (SQLPOINTER)SQL_OV_ODBC3, 0);
        if (!SQL_SUCCEEDED(g_db.AllocHandle(SQL_HANDLE_DBC, g_db.env, &g_db.dbc))) { CloseDb(); return false; }
        if (g_db.SetConnectAttrW)
        {
            g_db.SetConnectAttrW(g_db.dbc, SQL_ATTR_LOGIN_TIMEOUT, (SQLPOINTER)3, 0);
            g_db.SetConnectAttrW(g_db.dbc, SQL_ATTR_CONNECTION_TIMEOUT, (SQLPOINTER)3, 0);
        }
        SQLWCHAR out[512]; SQLSMALLINT outLen = 0;
        if (!SQL_SUCCEEDED(g_db.DriverConnectW(g_db.dbc, nullptr, g_connStr, SQL_NTS, out, ARRAYSIZE(out), &outLen, SQL_DRIVER_NOPROMPT)))
        {
            CloseDb();
            return false;
        }
        g_db.up = true;
        return true;
    }

    DWORD WINAPI DbWorkerProc(LPVOID)
    {
        while (!g_stopDb)
        {
            WaitForSingleObject(g_qEvent, 500);
            if (g_stopDb) { break; }
            for (;;)
            {
                DbTask t{};
                bool has = false;
                EnterCriticalSection(&g_qLock);
                if (g_qHead != g_qTail)
                {
                    t = g_queue[g_qHead];
                    g_qHead = (g_qHead + 1) % kQueueCap;
                    has = true;
                }
                LeaveCriticalSection(&g_qLock);
                if (!has) { break; }
                if (g_circuitOpen) { continue; }

                if (!ConnectDb())
                {
                    TripCircuitIfNeeded(L"ODBC ConnectDb failed");
                    continue;
                }

                SQLHSTMT stmt = nullptr;
                if (!SQL_SUCCEEDED(g_db.AllocHandle(SQL_HANDLE_STMT, g_db.dbc, &stmt)))
                {
                    CloseDb();
                    TripCircuitIfNeeded(L"SQLAllocHandle(STMT)");
                    continue;
                }

                wchar_t sql[256] = {};
                if (t.op == DbOpType::LoadState)
                {
                    _snwprintf_s(sql, _TRUNCATE, L"EXEC dbo.UP_PK_GetState %d", t.charId);
                }
                else if (t.op == DbOpType::SaveMode)
                {
                    _snwprintf_s(sql, _TRUNCATE, L"EXEC dbo.UP_PK_SetMode %d, %d", t.charId, t.arg1);
                }
                else if (t.op == DbOpType::AddPoints)
                {
                    _snwprintf_s(sql, _TRUNCATE, L"EXEC dbo.UP_PK_AddPoints %d, %d", t.charId, t.arg1);
                }
                else if (t.op == DbOpType::DecayTick)
                {
                    _snwprintf_s(sql, _TRUNCATE, L"EXEC dbo.UP_PK_DecayTick %d, %d", t.charId, t.arg1);
                }

                SQLRETURN rc = g_db.ExecDirectW(stmt, sql, SQL_NTS);
                if (SQL_SUCCEEDED(rc))
                {
                    ResetErrorCount();
                    if (t.op == DbOpType::LoadState && SQL_SUCCEEDED(g_db.Fetch(stmt)))
                    {
                        SQLINTEGER mode = 0, pts = 0;
                        SQLLEN ind1 = 0, ind2 = 0;
                        g_db.GetData(stmt, 1, SQL_C_SLONG, &mode, sizeof(mode), &ind1);
                        g_db.GetData(stmt, 2, SQL_C_SLONG, &pts, sizeof(pts), &ind2);
                        if (t.slot >= 0 && t.slot < kSlots && g_lockReady)
                        {
                            EnterCriticalSection(&g_lock);
                            if (g_slots[t.slot].charId == t.charId)
                            {
                                g_slots[t.slot].pkMode   = (int)mode;
                                g_slots[t.slot].pkPoints = (int)pts;
                                g_slots[t.slot].loaded   = true;
                                g_slots[t.slot].dirtySync= true;
                            }
                            LeaveCriticalSection(&g_lock);
                        }
                    }
                }
                else
                {
                    CloseDb();
                    TripCircuitIfNeeded(L"SQLExecDirectW failed");
                }
                g_db.FreeHandle(SQL_HANDLE_STMT, stmt);
            }
        }
        CloseDb();
        return 0;
    }

    // ── Safe CUser Helpers ───────────────────────────────────────────────────
    bool SafeReadSlotInfo(void* mgr, short idx, int& outUserIndex, int& outLevel, BYTE& outCombatMode)
    {
        outUserIndex = -1;
        outLevel = 0;
        outCombatMode = 0;
        __try
        {
            if (!mgr || !pIsValidIdx(idx) || !pIsInGame(mgr, idx)) { return false; }
            const BYTE* user = (const BYTE*)pGetUser(mgr, idx);
            if (!user) { return false; }
            outUserIndex  = *(const int*)(user + kOffUserIndex);
            outCombatMode = user[kOffCombatMode];
            outLevel      = P75_LevelOf(mgr, idx);
            return outUserIndex > 0;
        }
        __except (EXCEPTION_EXECUTE_HANDLER)
        {
            TripCircuitIfNeeded(L"SEH in SafeReadSlotInfo");
            return false;
        }
    }

    // ── Tradeable Loot Drop on Red/Black Death ───────────────────────────────
    void DropTradeableLootOnDeath(void* mgr, int victimSlot, BYTE* victimUser, int victimPts)
    {
        if (!mgr || !victimUser || victimPts < g_redThreshold) { return; }

        int candSlots[120] = {};
        int candCount = 0;
        const int bagSize = P96_BagSize();
        const int maxScan = (bagSize > 0 && bagSize <= 120) ? bagSize : 60;

        __try
        {
            for (int s = 0; s < maxScan && candCount < 120; ++s)
            {
                const BYTE* r = P96_BagRec(victimUser, s);
                if (!r) { continue; }
                const int code = *(const int*)r;
                if (code <= 0) { continue; }
                // Plate == 1 (inventory), Owner == 0 (tradeable / unbound)
                if (r[kRecPlate] == 1 && r[kRecOwner] == 0)
                {
                    candSlots[candCount++] = s;
                }
            }
        }
        __except (EXCEPTION_EXECUTE_HANDLER)
        {
            TripCircuitIfNeeded(L"SEH scanning bag on PK death");
            return;
        }

        if (candCount <= 0) { return; }

        int minDrop = (victimPts >= g_blackThreshold) ? 2 : 1;
        int maxDrop = (candCount < g_maxDropCount) ? candCount : g_maxDropCount;
        if (minDrop > maxDrop) { minDrop = maxDrop; }
        int dropNum = NextRand(minDrop, maxDrop);

        // Fisher-Yates partial shuffle
        for (int i = 0; i < dropNum; ++i)
        {
            int j = NextRand(i, candCount - 1);
            int tmp = candSlots[i];
            candSlots[i] = candSlots[j];
            candSlots[j] = tmp;

            int slot = candSlots[i];
            __try
            {
                BYTE* r = (BYTE*)P96_BagRec(victimUser, slot);
                if (!r) { continue; }
                int code = *(const int*)r;
                int amt  = *(const int*)(r + kRecAmount);
                int posx = r[kRecPosx];
                if (amt > 1)
                {
                    int pct = NextRand(g_stackDropPctMin, g_stackDropPctMax);
                    int dropAmt = (amt * pct + 99) / 100;
                    if (dropAmt < 1) { dropAmt = 1; }
                    if (dropAmt >= amt)
                    {
                        pEraseItem(mgr, nullptr, victimSlot, 1, posx);
                    }
                    else
                    {
                        BYTE copyRec[57];
                        memcpy(copyRec, r, 57);
                        *(int*)(copyRec + kRecAmount) = amt - dropAmt;
                        pWriteItem(mgr, nullptr, victimSlot, copyRec, nullptr);
                    }
                }
                else
                {
                    pEraseItem(mgr, nullptr, victimSlot, 1, posx);
                }
                Log::Line(L"    [P130] PK Death Drop: victimSlot=%d item=%d (amt=%d)", victimSlot, code, amt);
            }
            __except (EXCEPTION_EXECUTE_HANDLER)
            {
                TripCircuitIfNeeded(L"SEH dropping item on PK death");
                break;
            }
        }

        char msg[96];
        _snprintf_s(msg, _TRUNCATE, "PK Death Penalty: %d tradeable item(s) dropped!", dropNum);
        SendNoticeToSlot(mgr, victimSlot, msg);
    }

    // ── Hostile Target Gate (sub_556DB0) ─────────────────────────────────────
    // Returns: -1 = defer to stock sub_556DB0, 0 = force reject, 1 = force allow
    extern "C" int __stdcall P130_EvalCanAttack(void* mgr, short attackerIdx, short targetIdx, short skillId)
    {
        (void)skillId;
        if (!g_enabled || g_circuitOpen) { return -1; }
        if (attackerIdx == targetIdx) { return -1; }
        if (!pIsValidIdx(attackerIdx) || !pIsValidIdx(targetIdx)) { return -1; }

        int attUid = -1, tgtUid = -1;
        int attLvl = 0, tgtLvl = 0;
        BYTE attCombat = 0, tgtCombat = 0;

        if (!SafeReadSlotInfo(mgr, attackerIdx, attUid, attLvl, attCombat)) { return -1; }
        if (!SafeReadSlotInfo(mgr, targetIdx, tgtUid, tgtLvl, tgtCombat)) { return -1; }

        // Keep Challenge Fight / Duel / War (CUser+0x3E8D2 != 0) completely separate from PK
        if (attCombat != 0 || tgtCombat != 0) { return -1; }

        // Rule 1: Strict Level 20 Protection (PK only)
        if (attLvl < g_minLevel || tgtLvl < g_minLevel) { return 0; }
        if (!g_lockReady) { return -1; }

        DWORD now = GetTickCount();
        int attMode = 0, tgtPts = 0;
        DWORD tgtBlue = 0;
        bool triggerBlueSync = false;

        EnterCriticalSection(&g_lock);
        if (attackerIdx >= 0 && attackerIdx < kSlots) { attMode = g_slots[attackerIdx].pkMode; }
        if (targetIdx   >= 0 && targetIdx   < kSlots)
        {
            tgtPts  = g_slots[targetIdx].pkPoints;
            tgtBlue = g_slots[targetIdx].blueUntilTick;
        }

        const bool tgtBlueActive = (tgtBlue != 0 && (int)(tgtBlue - now) > 0);
        int result = -1;

        if (tgtBlueActive)
        {
            // Target currently has Blue flashing flag: anyone Lv20+ (even Peace) can attack without getting Blue flag
            result = 1;
        }
        else if (attMode == 1)
        {
            // Target has no Blue flag (even if Red/Black): requires PK Mode and triggers 30s Blue flag on attacker
            result = 1;
            if (attackerIdx >= 0 && attackerIdx < kSlots)
            {
                bool wasBlue = (g_slots[attackerIdx].blueUntilTick != 0 && (int)(g_slots[attackerIdx].blueUntilTick - now) > 0);
                g_slots[attackerIdx].blueUntilTick = now + (DWORD)g_blueSec * 1000u;
                if (!wasBlue)
                {
                    g_slots[attackerIdx].dirtySync = true;
                    triggerBlueSync = true;
                }
            }
        }

        if (result == 1 && targetIdx >= 0 && targetIdx < kSlots)
        {
            g_slots[targetIdx].lastAttackerIdx = attackerIdx;
            g_slots[targetIdx].lastAttackTick  = now;
        }
        LeaveCriticalSection(&g_lock);
        (void)triggerBlueSync;
        return result;
    }

    __declspec(naked) void StubCanAttack()
    {
        __asm
        {
            push  ecx
            push  edx
            movsx eax, word ptr [esp+0x14]   // skill
            push  eax
            movsx eax, word ptr [esp+0x14]   // target
            push  eax
            movsx eax, word ptr [esp+0x14]   // attacker
            push  eax
            push  ecx                        // mgr
            call  P130_EvalCanAttack
            pop   edx
            pop   ecx
            cmp   eax, 0
            je    force_reject
            cmp   eax, 1
            je    force_allow
            cmp   byte ptr [g_chainedAfterP42], 0
            jne   chain_p42
            push  ebp
            mov   ebp, esp
            sub   esp, 0x1C
            jmp   dword ptr [kCanAttackRes]
        chain_p42:
            jmp   dword ptr [g_origCanAttackTarget]
        force_reject:
            xor   eax, eax
            ret   0x0C
        force_allow:
            mov   eax, 1
            ret   0x0C
        }
    }

    // ── Synchronous Lethal Hit Hook (sub_4CB180@0x004CB180) ──────────────────
    extern "C" int __stdcall P130_OnLethalHit(void* mgr, short victimIdx)
    {
        if (!g_enabled || g_circuitOpen || !mgr || !g_lockReady) { return 0; }
        if (victimIdx < 0 || victimIdx >= kSlots || !pIsInGame(mgr, victimIdx)) { return 0; }

        BYTE* victimUser = nullptr;
        BYTE victimCombat = 0;
        bool isDead = false;
        int  curHp  = 1;
        __try
        {
            victimUser = (BYTE*)pGetUser(mgr, victimIdx);
            if (!victimUser) { return 0; }
            victimCombat = victimUser[kOffCombatMode];
            isDead       = (*(const DWORD*)(victimUser + kOffDeadFlag) != 0);
            curHp        = *(const int*)(victimUser + kOffCurHp);
        }
        __except (EXCEPTION_EXECUTE_HANDLER)
        {
            TripCircuitIfNeeded(L"SEH in P130_OnLethalHit");
            return 0;
        }

        // Challenge Fight / Duel / War: let stock sub_4CB180 handle it
        if (victimCombat != 0 || isDead || curHp > 0) { return 0; }

        DWORD now = GetTickCount();
        int killerIdx = -1;
        int victimPts = 0;
        DWORD victimBlue = 0;

        EnterCriticalSection(&g_lock);
        PkSlotState& s = g_slots[victimIdx];
        if (s.lastAttackerIdx >= 0 && s.lastAttackerIdx < kSlots && (DWORD)(now - s.lastAttackTick) <= 300000u)
        {
            killerIdx  = s.lastAttackerIdx;
            victimPts  = s.pkPoints;
            victimBlue = s.blueUntilTick;
        }
        if (killerIdx < 0)
        {
            LeaveCriticalSection(&g_lock);
            return 0;
        }
        s.lastAttackerIdx = -1;
        s.wasDead = true;
        LeaveCriticalSection(&g_lock);

        Log::Line(L"    [P130] Sync PK Death: victimSlot=%d killerSlot=%d hp=%d", (int)victimIdx, killerIdx, curHp);
        __try
        {
            const int a2 = (int)victimUser[0x5F];
            const int a3 = (int)*(const WORD*)(victimUser + 0x60);
            pSetDeadFlag(mgr, nullptr, victimIdx, 1, "P130 PK Death");
            pSendCharDead(mgr, nullptr, victimIdx, a2, a3, 0);

            // Ensure killer & other online players also receive 4053 (victimIdx, killerIdx) immediately
            void* tr = *(void**)((BYTE*)mgr + 4);
            if (tr)
            {
                BYTE pkt4053[4] = {};
                *(short*)(pkt4053 + 0) = victimIdx;
                *(short*)(pkt4053 + 2) = (short)killerIdx;
                for (int u = 0; u < kSlots; ++u)
                {
                    if (pIsInGame(mgr, (short)u))
                    {
                        pToClient(tr, nullptr, 4053, sizeof(pkt4053), u, pkt4053, 0, 0);
                    }
                }
            }
        }
        __except (EXCEPTION_EXECUTE_HANDLER)
        {
            TripCircuitIfNeeded(L"SEH calling pSetDeadFlag/pSendCharDead");
            return 0;
        }

        if (killerIdx != victimIdx && pIsInGame(mgr, (short)killerIdx))
        {
            const bool victimBlueActive = (victimBlue != 0 && (int)(victimBlue - now) > 0);
            if (!victimBlueActive)
            {
                int killerCharId = 0;
                EnterCriticalSection(&g_lock);
                g_slots[killerIdx].pkPoints += g_killPoints;
                g_slots[killerIdx].dirtySync = true;
                killerCharId = g_slots[killerIdx].charId;
                LeaveCriticalSection(&g_lock);
                if (killerCharId > 0)
                {
                    EnqueueDbTask(DbOpType::AddPoints, killerIdx, killerCharId, g_killPoints);
                }
                BroadcastPkSync(mgr, killerIdx);
                char msg[96];
                _snprintf_s(msg, _TRUNCATE, "PK Kill! +%d PK Points.", g_killPoints);
                SendNoticeToSlot(mgr, killerIdx, msg);
            }
            if (victimPts >= g_redThreshold)
            {
                DropTradeableLootOnDeath(mgr, victimIdx, victimUser, victimPts);
            }
        }
        return 1;
    }

    __declspec(naked) void StubLethalHit()
    {
        __asm
        {
            // ecx = mgr, [esp+4] = reason, [esp+8] = victimIdx
            push  ecx
            push  edx
            movsx eax, word ptr [esp+0x10]   // victimIdx ([esp+8] + 8 pushed bytes)
            push  eax
            push  ecx                        // mgr
            call  P130_OnLethalHit
            pop   edx
            pop   ecx
            test  eax, eax
            jnz   pk_handled
            push  ebp
            mov   ebp, esp
            sub   esp, 0x414
            jmp   dword ptr [kLethalRes]
        pk_handled:
            ret   0x04
        }
    }

    // ── Client Packet 6750 Handler (from sub_42A9D0) ─────────────────────────
    extern "C" void __stdcall P130_OnClientPkt(void* mgr, int userNum, BYTE* frame, int packetLen)
    {
        if (!g_enabled || g_circuitOpen || !mgr || userNum < 0 || userNum >= kSlots || !frame) { return; }
        int mode = -1;
        if (packetLen >= 35)      { mode = frame[33]; } // SendSecured (9 + 24 + 1)
        else if (packetLen >= 11) { mode = frame[9]; }  // raw body
        if (mode < 0 || mode > 2) { return; }

        int uid = -1, lvl = 0;
        BYTE combat = 0;
        if (!SafeReadSlotInfo(mgr, (short)userNum, uid, lvl, combat)) { return; }

        if (mode != 0 && lvl < g_minLevel)
        {
            SendNoticeToSlot(mgr, userNum, "PK mode requires Level 20 or higher.");
            BroadcastPkSync(mgr, userNum);
            return;
        }

        if (g_lockReady)
        {
            EnterCriticalSection(&g_lock);
            g_slots[userNum].pkMode    = mode;
            g_slots[userNum].charId    = uid;
            g_slots[userNum].dirtySync = false;
            LeaveCriticalSection(&g_lock);
        }
        EnqueueDbTask(DbOpType::SaveMode, userNum, uid, mode);
        BroadcastPkSync(mgr, userNum);
    }

    __declspec(naked) void StubDispPk()
    {
        __asm
        {
            mov   eax, dword ptr [ebp-0x10C8]
            cmp   eax, 0xAF                    // 6750 - 0x19AF = 0xAF
            je    ours
            jmp   dword ptr [g_prevDispDefault]
        ours:
            movsx edx, word ptr [ebp-0x34]     // packetLen
            push  edx
            lea   edx, [ebp-0x1048]            // frame
            push  edx
            movsx edx, word ptr [ebp-0x44]     // userNum
            push  edx
            mov   edx, dword ptr [ebp-0x10C4]
            mov   edx, dword ptr [edx+4]
            mov   edx, dword ptr [edx+0x34]    // CUserManager
            push  edx
            call  P130_OnClientPkt
            jmp   dword ptr [kDispTail]
        }
    }
}

// ── Shared Callbacks from P73 ────────────────────────────────────────────────
extern "C" void __stdcall P130_OnLogon(int kind, int userNum, BYTE* user, int userIndex)
{
    (void)kind; (void)user;
    if (!g_enabled || g_circuitOpen || userNum < 0 || userNum >= kSlots || !g_lockReady) { return; }
    EnterCriticalSection(&g_lock);
    memset(&g_slots[userNum], 0, sizeof(PkSlotState));
    g_slots[userNum].charId          = userIndex;
    g_slots[userNum].lastDecayTick   = GetTickCount();
    g_slots[userNum].lastAttackerIdx = -1;
    LeaveCriticalSection(&g_lock);
    if (userIndex > 0)
    {
        EnqueueDbTask(DbOpType::LoadState, userNum, userIndex, 0);
    }
}

extern "C" void __stdcall P130_OnConnFlag(int slot, int flag)
{
    if (!g_enabled || flag != 0 || slot < 0 || slot >= kSlots || !g_lockReady) { return; }
    EnterCriticalSection(&g_lock);
    memset(&g_slots[slot], 0, sizeof(PkSlotState));
    g_slots[slot].lastAttackerIdx = -1;
    LeaveCriticalSection(&g_lock);
}

extern "C" void __stdcall P130_OnUserTick(void* mgr, int userNum, BYTE* user)
{
    if (!g_enabled || g_circuitOpen || userNum < 0 || userNum >= kSlots || !g_lockReady || !user) { return; }
    DWORD now = GetTickCount();
    int charId = 0;
    bool doDecay = false;
    bool doSync  = false;
    bool justDied = false;
    int killerIdx = -1;
    int victimPts = 0;
    DWORD victimBlue = 0;

    bool isDead = false;
    int  curHp  = 1;
    BYTE victimCombat = 0;
    __try
    {
        isDead = (*(const DWORD*)(user + kOffDeadFlag) != 0);
        curHp  = *(const int*)(user + kOffCurHp);
        victimCombat = user[kOffCombatMode];
    }
    __except (EXCEPTION_EXECUTE_HANDLER) { TripCircuitIfNeeded(L"SEH reading kOffDeadFlag/kOffCurHp"); return; }

    // Challenge Fight / Duel / War deaths are handled by stock server — never by PK
    if (victimCombat != 0)
    {
        EnterCriticalSection(&g_lock);
        g_slots[userNum].wasDead = isDead;
        g_slots[userNum].lastAttackerIdx = -1;
        LeaveCriticalSection(&g_lock);
        return;
    }

    // If HP reached 0 in PK combat without stock duel/war flag, trigger official death (4053 + DeadFlag=1)
    if (!isDead && curHp <= 0)
    {
        bool hasRecentPkAttacker = false;
        int dbgKiller = -1;
        EnterCriticalSection(&g_lock);
        if (g_slots[userNum].lastAttackerIdx >= 0 && (DWORD)(now - g_slots[userNum].lastAttackTick) <= 300000u)
        {
            hasRecentPkAttacker = true;
            dbgKiller = g_slots[userNum].lastAttackerIdx;
        }
        LeaveCriticalSection(&g_lock);

        if (hasRecentPkAttacker)
        {
            Log::Line(L"    [P130] Triggering PK Death: victimSlot=%d killerSlot=%d hp=%d", userNum, dbgKiller, curHp);
            __try
            {
                pSetDeadFlag(mgr, nullptr, (short)userNum, 1, "P130 PK Death");
                pSendCharDead(mgr, nullptr, (short)userNum, 1, 0, 1);
                isDead = true;
            }
            __except (EXCEPTION_EXECUTE_HANDLER)
            {
                TripCircuitIfNeeded(L"SEH in pSetDeadFlag/pSendCharDead");
            }
        }
    }

    EnterCriticalSection(&g_lock);
    PkSlotState& s = g_slots[userNum];
    if (s.blueUntilTick != 0 && (int)(now - s.blueUntilTick) >= 0)
    {
        s.blueUntilTick = 0;
        s.dirtySync = true;
    }
    if (s.loaded && s.pkPoints > 0 && (DWORD)(now - s.lastDecayTick) >= 60000u)
    {
        s.lastDecayTick = now;
        s.pkPoints = (s.pkPoints > 1) ? (s.pkPoints - 1) : 0;
        charId = s.charId;
        doDecay = (charId > 0);
        s.dirtySync = true;
    }
    if (!s.wasDead && isDead)
    {
        justDied = true;
        if (s.lastAttackerIdx >= 0 && s.lastAttackerIdx < kSlots && (DWORD)(now - s.lastAttackTick) <= 300000u)
        {
            killerIdx  = s.lastAttackerIdx;
            victimPts  = s.pkPoints;
            victimBlue = s.blueUntilTick;
        }
        s.lastAttackerIdx = -1;
    }
    if (!isDead && s.wasDead)
    {
        s.lastAttackerIdx = -1;
    }
    s.wasDead = isDead;
    if (s.dirtySync || (s.loaded && !s.syncedOnLoad))
    {
        s.dirtySync    = false;
        s.syncedOnLoad = true;
        doSync         = true;
    }
    LeaveCriticalSection(&g_lock);

    if (doDecay) { EnqueueDbTask(DbOpType::DecayTick, userNum, charId, 1); }
    if (doSync)  { BroadcastPkSync(mgr, userNum); }

    if (justDied && killerIdx >= 0 && killerIdx != userNum && pIsInGame(mgr, (short)killerIdx))
    {
        const bool victimInnocent = (victimPts < g_redThreshold) && (victimBlue == 0 || (int)(victimBlue - now) <= 0);
        if (victimInnocent)
        {
            int killerCharId = 0;
            EnterCriticalSection(&g_lock);
            g_slots[killerIdx].pkPoints += g_killPoints;
            g_slots[killerIdx].dirtySync = true;
            killerCharId = g_slots[killerIdx].charId;
            LeaveCriticalSection(&g_lock);
            if (killerCharId > 0)
            {
                EnqueueDbTask(DbOpType::AddPoints, killerIdx, killerCharId, g_killPoints);
            }
            BroadcastPkSync(mgr, killerIdx);
            char msg[96];
            _snprintf_s(msg, _TRUNCATE, "PK Kill! +%d PK Points.", g_killPoints);
            SendNoticeToSlot(mgr, killerIdx, msg);
        }
        if (victimPts >= g_redThreshold)
        {
            DropTradeableLootOnDeath(mgr, userNum, user, victimPts);
        }
    }
}

extern "C" __declspec(dllexport) void __stdcall P130_GetStatus(int* outEnabled, int* outCircuitOpen, LONG* outErrCount)
{
    if (outEnabled)     { *outEnabled     = g_enabled; }
    if (outCircuitOpen) { *outCircuitOpen = g_circuitOpen; }
    if (outErrCount)    { *outErrCount    = g_errCount; }
}

PatchResult P130_PkSystem()
{
    InterlockedExchange(&g_enabled, 0);
    InterlockedExchange(&g_circuitOpen, 0);
    InterlockedExchange(&g_errCount, 0);

    if (!Config::GetBool(kSec, L"Enabled", false)) { return PatchResult::Disabled; }

    g_minLevel         = Config::GetInt(kSec, L"MinLevel", 20);
    g_killPoints       = Config::GetInt(kSec, L"KillPoints", 10);
    g_blueSec          = Config::GetInt(kSec, L"BlueDurationSec", 30);
    g_redThreshold     = Config::GetInt(kSec, L"RedThreshold", 30);
    g_blackThreshold   = Config::GetInt(kSec, L"BlackThreshold", 100);
    g_maxDropCount     = Config::GetInt(kSec, L"MaxDropCount", 3);
    g_stackDropPctMin  = Config::GetInt(kSec, L"StackDropPctMin", 10);
    g_stackDropPctMax  = Config::GetInt(kSec, L"StackDropPctMax", 30);
    g_circuitMaxErrors = Config::GetInt(kSec, L"CircuitBreakerMaxErrors", 5);

    wchar_t cfgConn[512] = {};
    Config::GetStr(kSec, L"ConnString", L"", cfgConn, ARRAYSIZE(cfgConn));
    if (cfgConn[0]) { lstrcpynW(g_connStr, cfgConn, ARRAYSIZE(g_connStr)); }

    if (!g_lockReady)
    {
        InitializeCriticalSection(&g_lock);
        InitializeCriticalSection(&g_qLock);
        g_lockReady = true;
    }
    memset(g_slots, 0, sizeof(g_slots));

    // 1. Hook sub_556DB0 (chain after P42 if present)
    const BYTE* p = (const BYTE*)kCanAttackVa;
    const BYTE kStockPrologue[6] = { 0x55, 0x8B, 0xEC, 0x83, 0xEC, 0x1C };
    if (p[0] == 0xE9)
    {
        g_chainedAfterP42 = true;
        g_origCanAttackTarget = (DWORD)(kCanAttackVa + 5 + *(const int*)(p + 1));
    }
    else if (memcmp(p, kStockPrologue, 6) == 0)
    {
        g_chainedAfterP42 = false;
    }
    else
    {
        Log::Line(L"    MISMATCH P130 @0x%08X: unexpected bytes %02X %02X %02X", kCanAttackVa, p[0], p[1], p[2]);
        return PatchResult::Mismatch;
    }
    if (!Hook::WriteJmp(kCanAttackVa, &StubCanAttack, 5))
    {
        Log::Line(L"    P130: WriteJmp @0x%08X failed", kCanAttackVa);
        return PatchResult::Mismatch;
    }

    // 2. Hook dispatcher ja @0x0042AE1B (chain before P120 or stock default)
    const BYTE* d = (const BYTE*)kDispJaSite;
    if (d[0] != 0x0F || d[1] != 0x87)
    {
        Log::Line(L"    MISMATCH P130 @0x%08X: expected ja (0F 87), got %02X %02X", kDispJaSite, d[0], d[1]);
        return PatchResult::Mismatch;
    }
    g_prevDispDefault = (DWORD)(kDispJaSite + 6 + *(const int*)(d + 2));
    BYTE jaNew[6] = { 0x0F, 0x87 };
    *(DWORD*)(jaNew + 2) = (DWORD)&StubDispPk - (kDispJaSite + 6);
    if (!Hook::WriteBytes(kDispJaSite, jaNew, 6))
    {
        Log::Line(L"    P130: WriteBytes @0x%08X failed", kDispJaSite);
        return PatchResult::Mismatch;
    }

    // 3. Hook sub_4CB180 (9-byte prologue) for synchronous PK death
    const BYTE kLethalOrig[9] = { 0x55, 0x8B, 0xEC, 0x81, 0xEC, 0x14, 0x04, 0x00, 0x00 };
    if (!Hook::Verify(kLethalVa, kLethalOrig, 9))
    {
        Log::Line(L"    MISMATCH P130 @0x%08X (sub_4CB180)", kLethalVa);
        return PatchResult::Mismatch;
    }
    if (!Hook::WriteJmp(kLethalVa, &StubLethalHit, 9))
    {
        Log::Line(L"    P130: WriteJmp @0x%08X failed", kLethalVa);
        return PatchResult::Mismatch;
    }

    g_qEvent = CreateEventW(nullptr, FALSE, FALSE, nullptr);
    g_stopDb = 0;
    g_dbThread = CreateThread(nullptr, 0, DbWorkerProc, nullptr, 0, nullptr);

    InterlockedExchange(&g_enabled, 1);
    P73_UserTickInstall();

    Log::Line(L"    P130: PK System active (MinLevel=%d, KillPts=%d, Red=%d, Black=%d, MaxDrop=%d, DispChain=0x%08X)",
              g_minLevel, g_killPoints, g_redThreshold, g_blackThreshold, g_maxDropCount, g_prevDispDefault);
    return PatchResult::Applied;
}
