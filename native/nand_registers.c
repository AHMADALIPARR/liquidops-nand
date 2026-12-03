/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
#include "nand_registers.h"

void nand_registers_reset(NandRegisters *regs) {
    int i;
    for (i = 0; i < 16; i++) {
        regs->r[i] = 0;
    }
}

uint32_t nand_registers_read(const NandRegisters *regs, uint8_t idx) {
    if (idx == 0) {
        return 0;
    }
    return regs->r[idx & 0xF];
}

void nand_registers_write(NandRegisters *regs, uint8_t idx, uint32_t v) {
    if (idx == 0) {
        return;
    }
    regs->r[idx & 0xF] = v;
}
