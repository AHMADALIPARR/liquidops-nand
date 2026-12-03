/* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 */
/* Test harness for the native NaNd Sharp core (not part of the core).
 * Usage: ./test_nand [golden-dir]
 * Prints PASS/FAIL per check; exit code 0 only when all pass. */
#include <stdio.h>
#include <string.h>
#include "nand_alu.h"
#include "nand_assembler.h"
#include "nand_codec.h"
#include "nand_disassembler.h"
#include "nand_loader.h"
#include "nand_vm.h"

static int passed = 0;
static int failed = 0;

#define CHECK(name, cond) do { \
    if (cond) { printf("PASS %s\n", name); passed++; } \
    else { printf("FAIL %s\n", name); failed++; } \
} while (0)

static int run_words(const uint16_t *prog, size_t n, NandMachine *m) {
    if (nand_vm_load(m, prog, n) != 0) return -1;
    (void)nand_vm_run(m, 1000);
    return 0;
}

static int load_golden(const char *dir, const char *name, NandMachine *m) {
    char path[512];
    size_t i = 0;
    size_t j = 0;
    while (dir[i] && i < sizeof(path) - 1) { path[i] = dir[i]; i++; }
    if (i > 0 && path[i - 1] != '/') path[i++] = '/';
    while (name[j] && i < sizeof(path) - 1) { path[i++] = name[j++]; }
    path[i] = '\0';
    return nand_loader_load_file(m, path);
}

int main(int argc, char **argv) {
    const char *dir = argc > 1 ? argv[1] : "../tests/golden";
    NandMachine m;
    uint32_t w;
    int i;

    /* 1. Raw round-trip: all 65,536 words, lossless. */
    {
        int ok = 1;
        for (w = 0; w < 65536; w++) {
            uint16_t word = (uint16_t)w;
            if (nand_raw_encode(nand_raw_decode(word)) != word) { ok = 0; break; }
        }
        CHECK("raw round-trip all 65536 words", ok);
    }
    /* 2. Semantic round-trip on canonical words only. */
    {
        int ok = 1;
        for (w = 0; w < 65536; w++) {
            NandRaw r = nand_raw_decode((uint16_t)w);
            if (!nand_raw_is_canonical(r)) continue;
            if (nand_encode(nand_decode(r)) != (uint16_t)w) { ok = 0; break; }
        }
        CHECK("semantic round-trip canonical words", ok);
    }
    /* 3. Truth table, bit 0 of the 32-bit NAND. */
    CHECK("nand truth table", (nand_alu_nand(0, 0) & 1) == 1
        && (nand_alu_nand(0, 1) & 1) == 1
        && (nand_alu_nand(1, 0) & 1) == 1
        && (nand_alu_nand(1, 1) & 1) == 0);
    /* 4. Derived ALU ops agree with C operators on samples. */
    {
        uint32_t a[] = {0, 1, 0xA5A5A5A5u, 0xFFFFFFFFu, 0x12345678u};
        uint32_t b[] = {0, 0xFFFFFFFFu, 0x3C3C3C3Cu, 0x0F0F0F0Fu, 0x87654321u};
        int ok = 1;
        for (i = 0; i < 5; i++) {
            if (nand_alu_and(a[i], b[i]) != (a[i] & b[i])) ok = 0;
            if (nand_alu_or(a[i], b[i]) != (a[i] | b[i])) ok = 0;
            if (nand_alu_xor(a[i], b[i]) != (a[i] ^ b[i])) ok = 0;
            if (nand_alu_not(a[i]) != ~a[i]) ok = 0;
        }
        CHECK("derived ALU ops == C operators", ok);
    }
    /* 5. Golden fixtures, loaded from disk, run, checked. */
    {
        uint16_t prog[8];
        CHECK("golden 01 loads", load_golden(dir, "01-halt.bin", &m) == 0);
        (void)nand_vm_run(&m, 1000);
        CHECK("golden 01 halted, no trap",
            m.halted && !m.trap && m.pc == 1);
        CHECK("golden 02 loads", load_golden(dir, "02-ldi-nand-halt.bin", &m) == 0);
        CHECK("golden 02 words", m.mem.cell[0] == 0x4101 && m.mem.cell[1] == 0x4201
            && m.mem.cell[2] == 0x0312 && m.mem.cell[3] == 0x1000);
        (void)nand_vm_run(&m, 1000);
        CHECK("golden 02 r3=NAND(1,1)=0xFFFFFFFE",
            nand_registers_read(&m.regs, 3) == 0xFFFFFFFEu && m.halted && !m.trap);
        CHECK("golden 03 loads", load_golden(dir, "03-not-zero.bin", &m) == 0);
        (void)nand_vm_run(&m, 1000);
        CHECK("golden 03 r2=NAND(0,0)=0xFFFFFFFF",
            nand_registers_read(&m.regs, 2) == 0xFFFFFFFFu);
        CHECK("golden 04 loads", load_golden(dir, "04-load-store.bin", &m) == 0);
        (void)nand_vm_run(&m, 1000);
        CHECK("golden 04 r2=5 mem[10]=5",
            nand_registers_read(&m.regs, 2) == 5 && m.mem.cell[10] == 5);
        CHECK("golden 05 loads", load_golden(dir, "05-jz.bin", &m) == 0);
        (void)nand_vm_run(&m, 1000);
        CHECK("golden 05 jz skips ldi r3,99",
            nand_registers_read(&m.regs, 3) == 0 && m.halted && !m.trap);
        (void)prog;
    }
    /* 6. R0 hard-wired 0. */
    {
        uint16_t prog[] = {0x4063, 0x1000};
        CHECK("R0 after ldi r0,99",
            run_words(prog, 2, &m) == 0
            && nand_registers_read(&m.regs, 0) == 0);
    }
    /* 7. Invalid opcode traps. */
    {
        uint16_t prog[] = {0x7000};
        CHECK("invalid opcode 0x7 traps",
            run_words(prog, 1, &m) == 0 && m.trap && m.halted);
    }
    /* 8. Out-of-range LOAD traps, target unchanged. */
    {
        /* ldi r1,0 ; nand r2,r1,r1 (r2=0xFFFFFFFF) ; load r3,r2,0 ; halt */
        uint16_t prog[] = {0x4100, 0x0211, 0x2320, 0x1000};
        CHECK("OOB load traps, r3 unchanged",
            run_words(prog, 4, &m) == 0 && m.trap && m.halted
            && nand_registers_read(&m.regs, 3) == 0);
    }
    /* 9. Assembler / disassembler round-trip; rejections. */
    {
        const char *src =
            "nand r3, r1, r2\n"
            "halt\n"
            "load r2, r0, 10\n"
            "store r1, r0, 10\n"
            "ldi r1, 171\n"
            "jmp r2\n"
            "jz r1, r2\n";
        uint16_t words[8];
        uint16_t words2[8];
        char buf[64];
        char text[512];
        int n, n2, ok = 1, pos = 0, k;
        n = nand_assemble(src, words, 8, NULL);
        CHECK("assembler emits 7 words", n == 7);
        for (k = 0; k < n && ok; k++) {
            int d = nand_disassemble_word(words[k], buf, sizeof(buf));
            int tl;
            if (d < 0) { ok = 0; break; }
            tl = (int)strlen(buf);
            if (pos + tl + 1 >= (int)sizeof(text)) { ok = 0; break; }
            memcpy(text + pos, buf, (size_t)tl);
            pos += tl;
            text[pos++] = '\n';
        }
        text[pos] = '\0';
        n2 = nand_assemble(text, words2, 8, NULL);
        if (n2 != n) ok = 0;
        for (k = 0; k < n && ok; k++) {
            if (words[k] != words2[k]) ok = 0;
        }
        CHECK("disassemble/assemble round-trip", ok);
        CHECK("assembler rejects add",
            nand_assemble("add r1, r2, r3", words, 8, NULL) < 0);
        CHECK("assembler rejects imm4 16",
            nand_assemble("load r1, r0, 16", words, 8, NULL) < 0);
        CHECK("assembler rejects r16",
            nand_assemble("nand r16, r0, r0", words, 8, NULL) < 0);
    }
    /* 10. LE serialisation. */
    {
        uint16_t ws[] = {0x4101, 0x0312, 0x1000};
        uint8_t bytes[6];
        uint16_t back[3];
        uint8_t odd[1] = {0x01};
        nand_loader_words_to_bytes(ws, 3, bytes);
        CHECK("LE bytes",
            bytes[0] == 0x01 && bytes[1] == 0x41 && bytes[4] == 0x00
            && bytes[5] == 0x10
            && nand_loader_bytes_to_words(bytes, 6, back, 3) == 3
            && back[0] == 0x4101 && back[2] == 0x1000
            && nand_loader_bytes_to_words(odd, 1, back, 3) < 0);
    }
    /* 11. AND / XOR programs agree with C operators. */
    {
        /* 165=0xA5, 60=0x3C: AND=0x24, XOR=0x99. */
        uint16_t prog[13];
        int n = nand_assemble("ldi r1, 165\nldi r2, 60\nnand r3, r1, r2\nnand r3, r3, r3\nhalt\n",
            prog, 5, NULL);
        CHECK("AND program r3=0xA5&0x3C=0x24",
            n == 5 && run_words(prog, 5, &m) == 0
            && nand_registers_read(&m.regs, 3) == 0x24);
        n = nand_assemble(
            "ldi r1, 165\nldi r2, 60\n"
            "nand r3, r1, r1\nnand r4, r2, r2\n"
            "nand r5, r1, r4\nnand r5, r5, r5\n"
            "nand r6, r3, r2\nnand r6, r6, r6\n"
            "nand r7, r5, r5\nnand r8, r6, r6\n"
            "nand r7, r7, r8\nhalt\n",
            prog, 13, NULL);
        CHECK("XOR program r7=0xA5^0x3C=0x99",
            n == 12 && run_words(prog, 12, &m) == 0
            && nand_registers_read(&m.regs, 7) == 0x99);
    }
    /* 12. JMP skips. */
    {
        uint16_t prog[4];
        int n = nand_assemble("ldi r1, 3\njmp r1\nldi r2, 99\nhalt\n", prog, 4, NULL);
        CHECK("JMP skips ldi r2,99",
            n == 4 && run_words(prog, 4, &m) == 0
            && nand_registers_read(&m.regs, 2) == 0 && m.halted);
    }

    printf("checks: %d/%d passed\n", passed, passed + failed);
    return failed ? 1 : 0;
}
