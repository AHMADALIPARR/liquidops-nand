/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
/* Fixed-capacity memory: M[0..65535], 16-bit cells.
 * All access is checked: out-of-range access returns -1 and leaves
 * the target unchanged; it never wraps and never traps the host.
 */
#ifndef NAND_MEMORY_H
#define NAND_MEMORY_H

#include <stdint.h>

#define NAND_MEM_SIZE 65536

typedef struct {
    uint16_t cell[NAND_MEM_SIZE];
} NandMemory;

void nand_memory_reset(NandMemory *mem);
/* Returns 0 on success, -1 when addr is out of range. */
int nand_memory_read(const NandMemory *mem, uint32_t addr, uint16_t *out);
int nand_memory_write(NandMemory *mem, uint32_t addr, uint16_t v);

#endif
