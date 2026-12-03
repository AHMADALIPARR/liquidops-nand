/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
#include "nand_disassembler.h"
#include <stdio.h>

int nand_disassemble(NandInstr in, char *buf, size_t cap) {
    int n = -1;
    switch (in.op) {
        case NAND_OP_NAND:
            n = snprintf(buf, cap, "nand r%u, r%u, r%u",
                in.dst, in.a, in.b);
            break;
        case NAND_OP_HALT:
            n = snprintf(buf, cap, "halt");
            break;
        case NAND_OP_LOAD:
            n = snprintf(buf, cap, "load r%u, r%u, %u",
                in.dst, in.a, in.b);
            break;
        case NAND_OP_STORE:
            n = snprintf(buf, cap, "store r%u, r%u, %u",
                in.dst, in.a, in.b);
            break;
        case NAND_OP_LDI:
            n = snprintf(buf, cap, "ldi r%u, %u", in.dst, in.imm8);
            break;
        case NAND_OP_JMP:
            n = snprintf(buf, cap, "jmp r%u", in.a);
            break;
        case NAND_OP_JZ:
            n = snprintf(buf, cap, "jz r%u, r%u", in.dst, in.a);
            break;
        default:
            n = snprintf(buf, cap, "invalid %u", in.op);
            break;
    }
    if (n < 0 || (size_t)n >= cap) return -1;
    return n;
}

int nand_disassemble_word(uint16_t w, char *buf, size_t cap) {
    return nand_disassemble(nand_decode(nand_raw_decode(w)), buf, cap);
}
