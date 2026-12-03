/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
/* VM driver: load a program at address 0 and run it bounded.
 * No allocation: the caller owns the machine and the program array.
 */
#ifndef NAND_VM_H
#define NAND_VM_H

#include <stddef.h>
#include <stdint.h>
#include "nand_transition.h"

/* Returns 0 on success, -1 when the program is longer than memory. */
int nand_vm_load(NandMachine *m, const uint16_t *prog, size_t nwords);
/* Runs until halted or the step budget is spent. Returns steps taken. */
uint32_t nand_vm_run(NandMachine *m, uint32_t budget);

#endif
