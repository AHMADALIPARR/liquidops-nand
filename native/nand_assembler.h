/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
/* Text assembler: the supplied syntax only.
 *   nand rD, rA, rB | halt | load rD, rA, imm4 | store rD, rA, imm4
 *   ldi rD, imm8 | jmp rA | jz rD, rA
 * Registers r0..r15 (alias zero for r0). Immediates decimal or 0x hex.
 * Labels ("name:") mark the current address; no jump-to-label syntax
 * exists in the spec, so labels are validated and otherwise ignored.
 * Comments start with ';' or '#'. No allocation: the caller supplies
 * the output word array and its capacity.
 * Returns the number of words emitted, or -1 on error (and, when
 * errline is non-NULL, the 1-based offending line in *errline).
 */
#ifndef NAND_ASSEMBLER_H
#define NAND_ASSEMBLER_H

#include <stddef.h>
#include <stdint.h>

int nand_assemble(const char *src, uint16_t *out, size_t cap, int *errline);

#endif
