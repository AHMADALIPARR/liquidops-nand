/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
/* NAND ALU: the only primitive is bitwise NAND, ~(a & b), on 32-bit
 * words. All derived operators reduce to it. Unsigned arithmetic
 * only: no signed overflow, no undefined behavior.
 */
#ifndef NAND_ALU_H
#define NAND_ALU_H

#include <stdint.h>

uint32_t nand_alu_nand(uint32_t a, uint32_t b);
uint32_t nand_alu_not(uint32_t x);
uint32_t nand_alu_and(uint32_t a, uint32_t b);
uint32_t nand_alu_or(uint32_t a, uint32_t b);
uint32_t nand_alu_xor(uint32_t a, uint32_t b);

#endif
