/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
#include "nand_assembler.h"
#include "nand_codec.h"

static int is_digit(char c) {
    return c >= '0' && c <= '9';
}

static int hex_val(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static int lower_eq(const char *a, const char *b) {
    while (*a && *b) {
        char ca = (*a >= 'A' && *a <= 'Z') ? (char)(*a + 32) : *a;
        char cb = (*b >= 'A' && *b <= 'Z') ? (char)(*b + 32) : *b;
        if (ca != cb) return 0;
        a++;
        b++;
    }
    return *a == *b;
}

/* Parse one tokenised line. Tokens are NUL-terminated in place. */
static int parse_reg(const char *s, uint8_t *out) {
    long v = 0;
    const char *p;
    if (lower_eq(s, "zero")) {
        *out = 0;
        return 0;
    }
    if (s[0] != 'r' && s[0] != 'R') return -1;
    p = s + 1;
    if (!*p) return -1;
    while (*p) {
        if (!is_digit(*p)) return -1;
        v = v * 10 + (*p - '0');
        if (v > 15) return -1;
        p++;
    }
    *out = (uint8_t)v;
    return 0;
}

static int parse_imm(const char *s, long lo, long hi, long *out) {
    long v = 0;
    const char *p = s;
    int any = 0;
    if (p[0] == '0' && (p[1] == 'x' || p[1] == 'X')) {
        int h;
        p += 2;
        while ((h = hex_val(*p)) >= 0) {
            v = v * 16 + h;
            if (v > hi) return -1;
            any = 1;
            p++;
        }
        if (!any || *p) return -1;
    } else {
        while (is_digit(*p)) {
            v = v * 10 + (*p - '0');
            if (v > hi) return -1;
            any = 1;
            p++;
        }
        if (!any || *p) return -1;
    }
    if (v < lo) return -1;
    *out = v;
    return 0;
}

int nand_assemble(const char *src, uint16_t *out, size_t cap, int *errline) {
    size_t n = 0;
    int lineno = 0;
    const char *p = src;
    if (errline) *errline = 0;
    while (*p) {
        /* One line, copied into a fixed scratch buffer. */
        char line[256];
        size_t len = 0;
        char *tok[5];
        int ntok = 0;
        int i;
        lineno++;
        while (*p && *p != '\n' && len < sizeof(line) - 1) {
            line[len++] = *p++;
        }
        /* Drop the remainder only when the line was truncated. */
        if (len == sizeof(line) - 1 && *p && *p != '\n') {
            while (*p && *p != '\n') p++;
        }
        if (*p == '\n') p++;
        line[len] = '\0';
        /* Strip comment. */
        for (i = 0; line[i]; i++) {
            if (line[i] == ';' || line[i] == '#') {
                line[i] = '\0';
                break;
            }
        }
        /* Tokenise on space, tab, comma, CR. */
        for (i = 0; line[i]; i++) {
            if (line[i] == ' ' || line[i] == '\t' || line[i] == ','
                    || line[i] == '\r') {
                line[i] = '\0';
            }
        }
        ntok = 0;
        for (i = 0; i < (int)len; i++) {
            if (line[i] != '\0' && (i == 0 || line[i - 1] == '\0')) {
                if (ntok < 5) tok[ntok++] = &line[i];
            }
        }
        if (ntok == 0) continue;
        /* Label line: single token ending in ':'. */
        if (ntok == 1) {
            size_t tl = 0;
            while (tok[0][tl]) tl++;
            if (tl > 0 && tok[0][tl - 1] == ':') {
                if (tl == 1) goto fail;
                continue;
            }
        }
        {
            NandInstr in;
            long imm = 0;
            in.op = 0;
            in.dst = 0;
            in.a = 0;
            in.b = 0;
            in.imm8 = 0;
            if (lower_eq(tok[0], "nand")) {
                if (ntok != 4) goto fail;
                if (parse_reg(tok[1], &in.dst) || parse_reg(tok[2], &in.a)
                        || parse_reg(tok[3], &in.b)) goto fail;
                in.op = NAND_OP_NAND;
            } else if (lower_eq(tok[0], "halt")) {
                if (ntok != 1) goto fail;
                in.op = NAND_OP_HALT;
            } else if (lower_eq(tok[0], "load")) {
                if (ntok != 4) goto fail;
                if (parse_reg(tok[1], &in.dst) || parse_reg(tok[2], &in.a)
                        || parse_imm(tok[3], 0, 15, &imm)) goto fail;
                in.op = NAND_OP_LOAD;
                in.b = (uint8_t)imm;
            } else if (lower_eq(tok[0], "store")) {
                if (ntok != 4) goto fail;
                if (parse_reg(tok[1], &in.dst) || parse_reg(tok[2], &in.a)
                        || parse_imm(tok[3], 0, 15, &imm)) goto fail;
                in.op = NAND_OP_STORE;
                in.b = (uint8_t)imm;
            } else if (lower_eq(tok[0], "ldi")) {
                if (ntok != 3) goto fail;
                if (parse_reg(tok[1], &in.dst)
                        || parse_imm(tok[2], 0, 255, &imm)) goto fail;
                in.op = NAND_OP_LDI;
                in.imm8 = (uint8_t)imm;
            } else if (lower_eq(tok[0], "jmp")) {
                if (ntok != 2) goto fail;
                if (parse_reg(tok[1], &in.a)) goto fail;
                in.op = NAND_OP_JMP;
            } else if (lower_eq(tok[0], "jz")) {
                if (ntok != 3) goto fail;
                if (parse_reg(tok[1], &in.dst) || parse_reg(tok[2], &in.a)) goto fail;
                in.op = NAND_OP_JZ;
            } else {
                goto fail;
            }
            if (n >= cap) goto fail;
            out[n++] = nand_encode(in);
        }
        continue;
    fail:
        if (errline) *errline = lineno;
        return -1;
    }
    return (int)n;
}
