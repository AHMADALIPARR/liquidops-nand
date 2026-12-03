/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
/* NaNd Sharp native codec -- PHASE 11.D.
 * Canonical ISA: 16-bit words, little-endian serialization,
 * OP[15:12] DST[11:8] A[7:4] B[3:0], entry at address 0, no header.
 * Raw-word decoding is separate from semantic decoding: every one of
 * the 65,536 raw words decodes losslessly to fields and back.
 * Canonical-encoding validation is separate from opcode validity.
 * Freestanding C11: no allocation, no I/O, no OS dependency.
 */
#ifndef NAND_CODEC_H
#define NAND_CODEC_H

#include <stdint.h>

typedef struct {
    uint8_t op;   /* bits [15:12] */
    uint8_t dst;  /* bits [11:8]  */
    uint8_t a;    /* bits [7:4]   */
    uint8_t b;    /* bits [3:0]   */
} NandRaw;

typedef enum {
    NAND_OP_NAND = 0,
    NAND_OP_HALT = 1,
    NAND_OP_LOAD = 2,
    NAND_OP_STORE = 3,
    NAND_OP_LDI = 4,
    NAND_OP_JMP = 5,
    NAND_OP_JZ = 6,
    NAND_OP_INVALID = 7 /* any op value 7..15 */
} NandOpcode;

typedef struct {
    uint8_t op;    /* NandOpcode; for invalid, the raw op value 7..15 */
    uint8_t dst;
    uint8_t a;
    uint8_t b;     /* LOAD/STORE: imm4 */
    uint8_t imm8;  /* LDI only: (a << 4) | b */
} NandInstr;

/* Raw layer: lossless for all 65,536 words. */
NandRaw nand_raw_decode(uint16_t w);
uint16_t nand_raw_encode(NandRaw r);
int nand_raw_equal(NandRaw x, NandRaw y);

/* Canonical: unused fields must be zero (HALT: dst=a=b=0;
 * JMP: dst=b=0; JZ: b=0). All other ops and all invalid ops are
 * canonical for every field combination. */
int nand_raw_is_canonical(NandRaw r);

/* Semantic layer: follows the supplied decoder exactly. */
NandInstr nand_decode(NandRaw r);
uint16_t nand_encode(NandInstr i);
int nand_instr_equal(NandInstr x, NandInstr y);

#endif
