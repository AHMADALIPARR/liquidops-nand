/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
#include "nand_codec.h"

NandRaw nand_raw_decode(uint16_t w) {
    NandRaw r;
    r.op = (uint8_t)((w >> 12) & 0xF);
    r.dst = (uint8_t)((w >> 8) & 0xF);
    r.a = (uint8_t)((w >> 4) & 0xF);
    r.b = (uint8_t)(w & 0xF);
    return r;
}

uint16_t nand_raw_encode(NandRaw r) {
    return (uint16_t)(((uint16_t)(r.op & 0xF) << 12)
        | ((uint16_t)(r.dst & 0xF) << 8)
        | ((uint16_t)(r.a & 0xF) << 4)
        | (uint16_t)(r.b & 0xF));
}

int nand_raw_equal(NandRaw x, NandRaw y) {
    return x.op == y.op && x.dst == y.dst && x.a == y.a && x.b == y.b;
}

int nand_raw_is_canonical(NandRaw r) {
    switch (r.op) {
        case NAND_OP_HALT:
            return r.dst == 0 && r.a == 0 && r.b == 0;
        case NAND_OP_JMP:
            return r.dst == 0 && r.b == 0;
        case NAND_OP_JZ:
            return r.b == 0;
        default:
            return 1;
    }
}

NandInstr nand_decode(NandRaw r) {
    NandInstr i;
    i.op = r.op;
    i.dst = r.dst;
    i.a = r.a;
    i.b = r.b;
    i.imm8 = 0;
    switch (r.op) {
        case NAND_OP_LDI:
            i.imm8 = (uint8_t)((r.a << 4) | r.b);
            break;
        default:
            break;
    }
    return i;
}

uint16_t nand_encode(NandInstr i) {
    NandRaw r;
    r.op = i.op;
    r.dst = i.dst;
    r.a = i.a;
    r.b = i.b;
    if (i.op == NAND_OP_LDI) {
        r.a = (uint8_t)((i.imm8 >> 4) & 0xF);
        r.b = (uint8_t)(i.imm8 & 0xF);
    }
    if (i.op == NAND_OP_HALT) {
        r.dst = 0;
        r.a = 0;
        r.b = 0;
    }
    if (i.op == NAND_OP_JMP) {
        r.dst = 0;
        r.b = 0;
    }
    if (i.op == NAND_OP_JZ) {
        r.b = 0;
    }
    return nand_raw_encode(r);
}

int nand_instr_equal(NandInstr x, NandInstr y) {
    return x.op == y.op && x.dst == y.dst && x.a == y.a && x.b == y.b
        && x.imm8 == y.imm8;
}
