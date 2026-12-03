/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
#include "nand_memory.h"

void nand_memory_reset(NandMemory *mem) {
    uint32_t i;
    for (i = 0; i < NAND_MEM_SIZE; i++) {
        mem->cell[i] = 0;
    }
}

int nand_memory_read(const NandMemory *mem, uint32_t addr, uint16_t *out) {
    if (addr >= NAND_MEM_SIZE) {
        return -1;
    }
    *out = mem->cell[addr];
    return 0;
}

int nand_memory_write(NandMemory *mem, uint32_t addr, uint16_t v) {
    if (addr >= NAND_MEM_SIZE) {
        return -1;
    }
    mem->cell[addr] = v;
    return 0;
}
