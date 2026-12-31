/*
 * Parse Lua text using PUC-Rio 5.5.1. Read the resulting prototype before
 * execution. This component is linked into the offline lowering tool only.
 */
#define LUA_CORE
#include "lprefix.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "lua.h"
#include "lauxlib.h"
#include "lstate.h"
#include "ldebug.h"
#include "lopcodes.h"
#include "lopnames.h"

_Static_assert(LUA_VERSION_RELEASE_NUM == 50501, "Lua 5.5.1 required");
_Static_assert(sizeof(lua_Integer) == 8 && sizeof(lua_Number) == 8, "wrong scalar types");

static void require(int ok, const char *why) {
    if (!ok) {
        fprintf(stderr, "%s\n", why);
        exit(1);
    }
}

static void constant(const TValue *v) {
    if (ttisinteger(v)) printf("I %lld\n", (long long)ivalue(v));
    else if (ttisfloat(v)) printf("F %a\n", fltvalue(v));
    else if (ttisstring(v)) {
        const TString *s = tsvalue(v);
        size_t n = tsslen(s);
        require(n > 0 && n <= 64, "field name length must be 1..64");
        printf("S ");
        for (size_t j = 0; j < n; ++j) printf("%02x", (unsigned char)getstr(s)[j]);
        putchar('\n');
    } else require(0, "unsupported constant type");
}

int main(void) {
    char buf[16385];
    size_t n = fread(buf, 1, sizeof buf, stdin);
    require(!ferror(stdin) && n < sizeof buf, "expected at most 16384 source bytes");
    lua_State *L = luaL_newstate();
    require(L != NULL, "Lua state allocation failed");
    if (luaL_loadbufferx(L, buf, n, "@input.lua", "t") != LUA_OK) {
        fprintf(stderr, "%s\n", lua_tostring(L, -1));
        lua_close(L);
        return 1;
    }
    const Proto *root = getproto(s2v(L->top.p - 1));
    /* Only a literal function returned directly by the chunk. */
    require(root->sizep == 1 && root->sizecode == 4 &&
            GET_OPCODE(root->code[0]) == OP_VARARGPREP &&
            GET_OPCODE(root->code[1]) == OP_CLOSURE && GETARG_A(root->code[1]) == 0 &&
            GET_OPCODE(root->code[2]) == OP_RETURN && GETARG_A(root->code[2]) == 0 &&
            GETARG_B(root->code[2]) == 2 && GET_OPCODE(root->code[3]) == OP_RETURN,
            "expected a chunk returning one function");
    const Proto *p = root->p[0];
    require(!p->sizeupvalues && !p->sizep && !isvararg(p) && p->numparams == 5,
            "expected five parameters, no closures, upvalues, globals or varargs");
    require(p->sizecode <= 512 && p->maxstacksize <= 96, "function too large");
    printf("P %d %d\n", p->sizek, p->sizecode);
    for (int j = 0; j < p->sizek; ++j) constant(&p->k[j]);
    for (int pc = 0; pc < p->sizecode; ++pc) {
        const Instruction i = p->code[pc];
        printf("%s %d %d %d %d %d %d %d %d %d %d %d %d\n",
               opnames[GET_OPCODE(i)], luaG_getfuncline(p, pc),
               GETARG_A(i), GETARG_B(i), GETARG_C(i), GETARG_k(i),
               GETARG_Bx(i), GETARG_sBx(i), GETARG_sJ(i), GETARG_sB(i), GETARG_sC(i),
               GETARG_vB(i), GETARG_vC(i));
    }
    lua_close(L);
    return 0;
}
