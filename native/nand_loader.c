/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
#include "nand_loader.h"
#include "nand_vm.h"
#include <stdio.h>

void nand_loader_words_to_bytes(const uint16_t *words, size_t nwords,
        uint8_t *bytes) {
    size_t i;
    for (i = 0; i < nwords; i++) {
        bytes[2 * i] = (uint8_t)(words[i] & 0xFF);
        bytes[2 * i + 1] = (uint8_t)((words[i] >> 8) & 0xFF);
    }
}

int nand_loader_bytes_to_words(const uint8_t *bytes, size_t nbytes,
        uint16_t *words, size_t cap) {
    size_t i;
    size_t nwords;
    if (nbytes % 2 != 0) {
        return -1;
    }
    nwords = nbytes / 2;
    if (nwords > cap) {
        return -1;
    }
    for (i = 0; i < nwords; i++) {
        words[i] = (uint16_t)((uint16_t)bytes[2 * i]
            | ((uint16_t)bytes[2 * i + 1] << 8));
    }
    return (int)nwords;
}

int nand_loader_load_bytes(NandMachine *m, const uint8_t *bytes, size_t nbytes) {
    uint16_t prog[NAND_MEM_SIZE];
    int n;
    nand_machine_reset(m);
    n = nand_loader_bytes_to_words(bytes, nbytes, prog, NAND_MEM_SIZE);
    if (n < 0) {
        return -1;
    }
    return nand_vm_load(m, prog, (size_t)n);
}

int nand_loader_load_file(NandMachine *m, const char *path) {
    FILE *f = fopen(path, "rb");
    static uint8_t bytes[2 * NAND_MEM_SIZE];
    long size = 0;
    int rc;
    if (!f) {
        return -1;
    }
    if (fseek(f, 0, SEEK_END) != 0) {
        fclose(f);
        return -1;
    }
    size = ftell(f);
    if (size < 0 || size > (long)sizeof(bytes)) {
        fclose(f);
        return -1;
    }
    if (fseek(f, 0, SEEK_SET) != 0) {
        fclose(f);
        return -1;
    }
    if (size > 0 && fread(bytes, 1, (size_t)size, f) != (size_t)size) {
        fclose(f);
        return -1;
    }
    fclose(f);
    rc = nand_loader_load_bytes(m, bytes, (size_t)size);
    return rc;
}
