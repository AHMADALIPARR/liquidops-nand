/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
/* Disassembler: the exact inverse of the assembler for defined
 * instructions. Returns the number of characters written (excluding
 * the NUL), or -1 when the buffer is too small. Invalid opcodes
 * disassemble as "invalid <op>". */
#ifndef NAND_DISASSEMBLER_H
#define NAND_DISASSEMBLER_H

#include <stddef.h>
#include <stdint.h>
#include "nand_codec.h"

int nand_disassemble(NandInstr in, char *buf, size_t cap);
int nand_disassemble_word(uint16_t w, char *buf, size_t cap);

#endif
