// SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
// test_exit42_elf.cpp -- verifies the embedded exit(42) ELF: header
// fields against the readelf record, the three decoded instructions
// against the NASM source, and the embedded bytes against pasted.elf.
#include <cstdio>
#include <cstdint>
#include <cstring>

#include "elf64.h"
#include "exit42_elf.h"

namespace {

int failures = 0;

void check(bool ok, const char* what) {
  std::printf("[%s] %s\n", ok ? "ok  " : "FAIL", what);
  if (!ok) ++failures;
}

}  // namespace

int main() {
  // 1. The embedded image parses, and every field matches readelf.
  elf64::Parsed p;
  check(elf64::parse(elf::kExit42Elf, elf::kExit42ElfSize, p),
        "parse embedded ELF");
  check(p.type == elf64::kTypeExec, "e_type == ET_EXEC");
  check(p.machine == elf64::kMachineX86_64, "e_machine == EM_X86_64");
  check(p.entry == elf::kExit42Entry, "e_entry == 0x400078");
  check(p.phoff == 64, "e_phoff == 64");
  check(p.shoff == 0, "e_shoff == 0 (no sections)");
  check(p.ehsize == 64, "e_ehsize == 64");
  check(p.phentsize == 56, "e_phentsize == 56");
  check(p.phnum == 1, "e_phnum == 1");
  check(p.shnum == 0, "e_shnum == 0");
  check(p.p_type == elf64::kPtLoad, "p_type == PT_LOAD");
  check(p.p_flags == (elf64::kPfR | elf64::kPfX), "p_flags == R+X");
  check(p.p_offset == 0, "p_offset == 0");
  check(p.p_vaddr == 0x400000, "p_vaddr == 0x400000");
  check(p.p_paddr == 0x400000, "p_paddr == 0x400000");
  check(p.p_filesz == 0x84, "p_filesz == 0x84");
  check(p.p_memsz == 0x84, "p_memsz == 0x84");
  check(p.p_align == 0x1000, "p_align == 0x1000");
  check(p.code_size == 12, "code at entry is 12 bytes");

  // 2. The code decodes to exactly the NASM source.
  const std::uint8_t* c = p.code;
  elf64::Instr i0 = elf64::decode_one(c, p.code_size);
  check(i0.op == elf64::Op::kMovEdiImm32 && i0.imm == elf::kExit42Code &&
            i0.size == 5,
        "mov edi, 42");
  elf64::Instr i1 = elf64::decode_one(c + 5, p.code_size - 5);
  check(i1.op == elf64::Op::kMovEaxImm32 && i1.imm == elf::kExit42Syscall &&
            i1.size == 5,
        "mov eax, 60 (exit)");
  elf64::Instr i2 = elf64::decode_one(c + 10, p.code_size - 10);
  check(i2.op == elf64::Op::kSyscall && i2.size == 2, "syscall");
  check(5 + 5 + 2 == 12, "instructions consume all 12 code bytes");

  // 3. The parser fails closed on corruption (magic, machine, truncation).
  std::uint8_t bad[elf::kExit42ElfSize];
  std::memcpy(bad, elf::kExit42Elf, elf::kExit42ElfSize);
  elf64::Parsed q;
  bad[1] = 'X';
  check(!elf64::parse(bad, elf::kExit42ElfSize, q), "bad magic rejected");
  std::memcpy(bad, elf::kExit42Elf, elf::kExit42ElfSize);
  bad[0x12] = 0x00;  // e_machine low byte: no longer x86-64
  check(!elf64::parse(bad, elf::kExit42ElfSize, q), "bad machine rejected");
  check(!elf64::parse(elf::kExit42Elf, 63, q), "truncated header rejected");
  check(!elf64::parse(nullptr, elf::kExit42ElfSize, q), "null rejected");

  // 4. The embedded bytes are byte-identical to pasted.elf on disk.
  std::FILE* f = std::fopen("pasted.elf", "rb");
  check(f != nullptr, "open pasted.elf");
  std::uint8_t disk[256];
  const std::size_t n = f != nullptr ? std::fread(disk, 1, sizeof(disk), f) : 0;
  if (f != nullptr) std::fclose(f);
  check(n == elf::kExit42ElfSize, "pasted.elf is 132 bytes");
  check(n == elf::kExit42ElfSize &&
            std::memcmp(disk, elf::kExit42Elf, n) == 0,
        "embedded bytes == pasted.elf");

  std::printf("exit42 ELF: %d failure(s); entry 0x%llx, exit code %u\n",
              failures, static_cast<unsigned long long>(p.entry),
              elf::kExit42Code);
  return failures == 0 ? 0 : 1;
}
