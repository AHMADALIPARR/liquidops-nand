/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
/* Machine transition: one deterministic step of the canonical ISA.
 * Cycle: IR <- M[PC]; PC <- PC + 1 (16-bit wrap); decode; execute.
 * Invalid opcode (7..15) or out-of-range memory access sets trap,
 * halts, and leaves the target unchanged. HALT halts.
 */
#ifndef NAND_TRANSITION_H
#define NAND_TRANSITION_H

#include <stdint.h>
#include "nand_memory.h"
#include "nand_registers.h"

typedef struct {
    NandRegisters regs;
    NandMemory mem;
    uint16_t pc;
    int halted;
    int trap;
} NandMachine;

void nand_machine_reset(NandMachine *m);
void nand_machine_step(NandMachine *m);

#endif
