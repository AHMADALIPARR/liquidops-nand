/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
/* nand_stepdiff: print the full machine state after every step.
 * Usage: nand_stepdiff <file.bin> [max-steps]
 *
 * One line per state, step 0 = after load:
 *   step=<n> pc=<pc> halted=<0/1> trap=<0/1>
 *   regs=<r0..r15, 8 lowercase hex each, comma-separated>
 *   memhash=<16 lowercase hex, FNV-1a 64-bit over all 65536 cells,
 *            low byte then high byte per cell, address order>
 *   changed=<addr:value,... | ->  (cells differing from the previous
 *            printed state; addr decimal, value 4 lowercase hex)
 *
 * The Haskell driver (nand-stepdiff-run) prints the identical format;
 * the comparator diffs the two transcripts byte for byte.
 *
 * SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "nand_loader.h"
#include "nand_registers.h"
#include "nand_transition.h"

static uint64_t memhash(const NandMachine *m) {
    uint64_t h = 14695981039346656037ULL;
    for (int i = 0; i < NAND_MEM_SIZE; i++) {
        uint16_t c = m->mem.cell[i];
        h ^= (uint64_t)(c & 0xFF);
        h *= 1099511628211ULL;
        h ^= (uint64_t)((c >> 8) & 0xFF);
        h *= 1099511628211ULL;
    }
    return h;
}

static void print_state(const NandMachine *m, uint32_t step,
                        const uint16_t *prev) {
    printf("step=%u pc=%u halted=%d trap=%d regs=",
           (unsigned)step, (unsigned)m->pc,
           m->halted ? 1 : 0, m->trap ? 1 : 0);
    for (int r = 0; r < 16; r++) {
        printf("%08x", (unsigned)nand_registers_read(&m->regs, (uint8_t)r));
        if (r < 15) putchar(',');
    }
    printf(" memhash=%016llx changed=",
           (unsigned long long)memhash(m));
    int any = 0;
    for (int i = 0; i < NAND_MEM_SIZE; i++) {
        if (m->mem.cell[i] != prev[i]) {
            if (any) putchar(',');
            printf("%d:%04x", i, (unsigned)m->mem.cell[i]);
            any = 1;
        }
    }
    if (!any) putchar('-');
    putchar('\n');
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: nand_stepdiff <file.bin> [max-steps]\n");
        return 2;
    }
    long max_steps = 10000;
    if (argc >= 3) {
        max_steps = strtol(argv[2], NULL, 10);
        if (max_steps <= 0) {
            fprintf(stderr, "nand_stepdiff: max-steps must be positive\n");
            return 2;
        }
    }

    NandMachine m;
    nand_machine_reset(&m);
    if (nand_loader_load_file(&m, argv[1]) != 0) {
        fprintf(stderr, "nand_stepdiff: load failed: %s\n", argv[1]);
        return 1;
    }

    static uint16_t prev[NAND_MEM_SIZE];
    memset(prev, 0, sizeof prev);
    print_state(&m, 0, prev);
    memcpy(prev, m.mem.cell, sizeof prev);

    uint32_t steps = 0;
    while (!m.halted && steps < (uint32_t)max_steps) {
        nand_machine_step(&m);
        steps++;
        print_state(&m, steps, prev);
        memcpy(prev, m.mem.cell, sizeof prev);
    }
    return 0;
}
