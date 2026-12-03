/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
/* Fixed-capacity register file: R[0..15], 32-bit each.
 * R0 is hard-wired 0: writes to R0 are ignored, reads return 0.
 */
#ifndef NAND_REGISTERS_H
#define NAND_REGISTERS_H

#include <stdint.h>

typedef struct {
    uint32_t r[16];
} NandRegisters;

void nand_registers_reset(NandRegisters *regs);
uint32_t nand_registers_read(const NandRegisters *regs, uint8_t idx);
void nand_registers_write(NandRegisters *regs, uint8_t idx, uint32_t v);

#endif
