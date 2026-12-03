/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
/* Loader: canonical binary format -- contiguous 16-bit little-endian
 * words, loaded at address 0, no header, no relocation, no magic.
 * The byte-array loader is in the portable core; the file loader is
 * the platform interface and lives here so the core stays free of
 * file I/O. Returns 0 on success, -1 on error.
 */
#ifndef NAND_LOADER_H
#define NAND_LOADER_H

#include <stddef.h>
#include <stdint.h>
#include "nand_transition.h"

/* Load LE bytes into the machine. Odd byte count or a program longer
 * than memory is an error; the machine is left reset on error. */
int nand_loader_load_bytes(NandMachine *m, const uint8_t *bytes, size_t nbytes);
/* Read a whole file and load it the same way. */
int nand_loader_load_file(NandMachine *m, const char *path);

/* Explicit little-endian serialisation (no host-endian assumption). */
void nand_loader_words_to_bytes(const uint16_t *words, size_t nwords,
    uint8_t *bytes);
int nand_loader_bytes_to_words(const uint8_t *bytes, size_t nbytes,
    uint16_t *words, size_t cap);

#endif
