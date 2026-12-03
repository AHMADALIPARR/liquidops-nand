/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
#include "nand_vm.h"

int nand_vm_load(NandMachine *m, const uint16_t *prog, size_t nwords) {
    size_t i;
    if (nwords > NAND_MEM_SIZE) {
        return -1;
    }
    nand_machine_reset(m);
    for (i = 0; i < nwords; i++) {
        m->mem.cell[i] = prog[i];
    }
    return 0;
}

uint32_t nand_vm_run(NandMachine *m, uint32_t budget) {
    uint32_t n = 0;
    while (!m->halted && n < budget) {
        nand_machine_step(m);
        n++;
    }
    return n;
}
