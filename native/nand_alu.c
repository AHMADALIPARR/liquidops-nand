/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
#include "nand_alu.h"

uint32_t nand_alu_nand(uint32_t a, uint32_t b) {
    return ~(a & b);
}

uint32_t nand_alu_not(uint32_t x) {
    return nand_alu_nand(x, x);
}

uint32_t nand_alu_and(uint32_t a, uint32_t b) {
    return nand_alu_not(nand_alu_nand(a, b));
}

uint32_t nand_alu_or(uint32_t a, uint32_t b) {
    return nand_alu_nand(nand_alu_not(a), nand_alu_not(b));
}

uint32_t nand_alu_xor(uint32_t a, uint32_t b) {
    return nand_alu_or(nand_alu_and(a, nand_alu_not(b)),
        nand_alu_and(nand_alu_not(a), b));
}
