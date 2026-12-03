/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
/* nand_run: run one NAND binary on the native C11 VM and print the final
 * machine state. Usage: nand_run <file.bin> [max-steps]
 *
 * This is the differential-check runner for NAND# lowered binaries: the
 * Haskell driver writes tests/nsharp/<name>.bin, this binary executes them
 * on the C core, and the printed registers are compared against the Haskell
 * VM's readback. Freestanding core, no allocation in the VM itself.
 *
 * SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
 */
#include <stdio.h>
#include <stdlib.h>

#include "nand_loader.h"
#include "nand_registers.h"
#include "nand_transition.h"
#include "nand_vm.h"

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: nand_run <file.bin> [max-steps]\n");
        return 2;
    }
    long max_steps = 10000;
    if (argc >= 3) {
        max_steps = strtol(argv[2], NULL, 10);
        if (max_steps <= 0) {
            fprintf(stderr, "nand_run: max-steps must be positive\n");
            return 2;
        }
    }

    NandMachine m;
    nand_machine_reset(&m);
    if (nand_loader_load_file(&m, argv[1]) != 0) {
        fprintf(stderr, "nand_run: load failed: %s\n", argv[1]);
        return 1;
    }

    uint32_t steps = nand_vm_run(&m, (uint32_t)max_steps);

    printf("halted=%d trap=%d pc=%u steps=%u\n",
           m.halted ? 1 : 0, m.trap ? 1 : 0,
           (unsigned)m.pc, (unsigned)steps);
    for (int r = 0; r < 16; r++) {
        printf("r%d=0x%08x\n", r,
               (unsigned)nand_registers_read(&m.regs, (uint8_t)r));
    }
    return 0;
}
