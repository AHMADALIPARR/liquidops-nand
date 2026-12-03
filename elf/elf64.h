// SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
// elf64.h -- minimal ELF64 encoding: header / program-header layout,
// little-endian field readers, a strict validator, and a decoder for
// the three instructions of the exit(42) binary. Header-only, no
// allocation, no OS calls. Field offsets follow the System V gABI.
#pragma once

#include <cstddef>
#include <cstdint>

namespace elf64 {

// --- e_ident ---
inline constexpr std::size_t kIdentSize = 16;
inline constexpr std::uint8_t kMagic[4] = {0x7f, 'E', 'L', 'F'};
inline constexpr std::uint8_t kClass64 = 2;  // EI_CLASS: 64-bit
inline constexpr std::uint8_t kDataLe = 1;   // EI_DATA: little-endian
inline constexpr std::uint8_t kVersionCurrent = 1;

// --- e_type ---
inline constexpr std::uint16_t kTypeExec = 2;  // ET_EXEC

// --- e_machine ---
inline constexpr std::uint16_t kMachineX86_64 = 62;  // EM_X86_64

// --- p_type ---
inline constexpr std::uint32_t kPtLoad = 1;  // PT_LOAD

// --- p_flags ---
inline constexpr std::uint32_t kPfX = 1;
inline constexpr std::uint32_t kPfW = 2;
inline constexpr std::uint32_t kPfR = 4;

// --- Elf64_Ehdr layout (64 bytes) ---
struct Ehdr {
  std::uint8_t ident[kIdentSize];  // 0x00
  std::uint16_t type;              // 0x10
  std::uint16_t machine;           // 0x12
  std::uint32_t version;           // 0x14
  std::uint64_t entry;             // 0x18
  std::uint64_t phoff;             // 0x20
  std::uint64_t shoff;             // 0x28
  std::uint32_t flags;             // 0x30
  std::uint16_t ehsize;            // 0x34
  std::uint16_t phentsize;         // 0x36
  std::uint16_t phnum;             // 0x38
  std::uint16_t shentsize;         // 0x3A
  std::uint16_t shnum;             // 0x3C
  std::uint16_t shstrndx;          // 0x3E
};

// --- Elf64_Phdr layout (56 bytes) ---
struct Phdr {
  std::uint32_t type;    // 0x00
  std::uint32_t flags;   // 0x04
  std::uint64_t offset;  // 0x08
  std::uint64_t vaddr;   // 0x10
  std::uint64_t paddr;   // 0x18
  std::uint64_t filesz;  // 0x20
  std::uint64_t memsz;   // 0x28
  std::uint64_t align;   // 0x30
};

static_assert(sizeof(Ehdr) == 64, "Elf64_Ehdr must be 64 bytes");
static_assert(sizeof(Phdr) == 56, "Elf64_Phdr must be 56 bytes");
static_assert(offsetof(Ehdr, entry) == 0x18, "e_entry at 0x18");
static_assert(offsetof(Ehdr, phoff) == 0x20, "e_phoff at 0x20");
static_assert(offsetof(Phdr, filesz) == 0x20, "p_filesz at 0x20");

// --- Little-endian readers (explicit; no host-endian assumption) ---
inline std::uint16_t read_u16le(const std::uint8_t* p) {
  return static_cast<std::uint16_t>(p[0] | (p[1] << 8));
}

inline std::uint32_t read_u32le(const std::uint8_t* p) {
  return static_cast<std::uint32_t>(p[0]) |
         (static_cast<std::uint32_t>(p[1]) << 8) |
         (static_cast<std::uint32_t>(p[2]) << 16) |
         (static_cast<std::uint32_t>(p[3]) << 24);
}

inline std::uint64_t read_u64le(const std::uint8_t* p) {
  return static_cast<std::uint64_t>(read_u32le(p)) |
         (static_cast<std::uint64_t>(read_u32le(p + 4)) << 32);
}

// --- Parsed view of a validated ELF64 image ---
struct Parsed {
  std::uint16_t type = 0;
  std::uint16_t machine = 0;
  std::uint64_t entry = 0;
  std::uint64_t phoff = 0;
  std::uint64_t shoff = 0;
  std::uint16_t ehsize = 0;
  std::uint16_t phentsize = 0;
  std::uint16_t phnum = 0;
  std::uint16_t shentsize = 0;
  std::uint16_t shnum = 0;
  std::uint32_t p_type = 0;
  std::uint32_t p_flags = 0;
  std::uint64_t p_offset = 0;
  std::uint64_t p_vaddr = 0;
  std::uint64_t p_paddr = 0;
  std::uint64_t p_filesz = 0;
  std::uint64_t p_memsz = 0;
  std::uint64_t p_align = 0;
  // Code bytes at the entry point (entry - p_vaddr + p_offset).
  const std::uint8_t* code = nullptr;
  std::size_t code_size = 0;
};

// Strict validation of the minimal static EXEC this tree carries.
// Fails closed on: short buffer, bad magic, wrong class/data/version,
// non-EXEC type, non-x86-64 machine, wrong header sizes, missing or
// out-of-bounds program header, non-LOAD first segment, entry point
// outside the loaded segment.
inline bool parse(const std::uint8_t* bytes, std::size_t size, Parsed& out) {
  if (bytes == nullptr || size < sizeof(Ehdr)) return false;
  for (std::size_t i = 0; i < 4; ++i) {
    if (bytes[i] != kMagic[i]) return false;
  }
  if (bytes[4] != kClass64) return false;   // EI_CLASS
  if (bytes[5] != kDataLe) return false;    // EI_DATA
  if (bytes[6] != kVersionCurrent) return false;  // EI_VERSION

  Parsed p;
  p.type = read_u16le(bytes + 0x10);
  p.machine = read_u16le(bytes + 0x12);
  if (read_u32le(bytes + 0x14) != 1) return false;  // e_version
  p.entry = read_u64le(bytes + 0x18);
  p.phoff = read_u64le(bytes + 0x20);
  p.shoff = read_u64le(bytes + 0x28);
  p.ehsize = read_u16le(bytes + 0x34);
  p.phentsize = read_u16le(bytes + 0x36);
  p.phnum = read_u16le(bytes + 0x38);
  p.shentsize = read_u16le(bytes + 0x3A);
  p.shnum = read_u16le(bytes + 0x3C);

  if (p.type != kTypeExec) return false;
  if (p.machine != kMachineX86_64) return false;
  if (p.ehsize != sizeof(Ehdr)) return false;
  if (p.phentsize != sizeof(Phdr)) return false;
  if (p.phnum < 1) return false;
  if (p.phoff + sizeof(Phdr) > size) return false;

  const std::uint8_t* ph = bytes + p.phoff;
  p.p_type = read_u32le(ph + 0x00);
  p.p_flags = read_u32le(ph + 0x04);
  p.p_offset = read_u64le(ph + 0x08);
  p.p_vaddr = read_u64le(ph + 0x10);
  p.p_paddr = read_u64le(ph + 0x18);
  p.p_filesz = read_u64le(ph + 0x20);
  p.p_memsz = read_u64le(ph + 0x28);
  p.p_align = read_u64le(ph + 0x30);

  if (p.p_type != kPtLoad) return false;
  if (p.p_offset + p.p_filesz > size) return false;
  if (p.entry < p.p_vaddr) return false;
  if (p.entry - p.p_vaddr >= p.p_filesz) return false;

  const std::uint64_t off = p.p_offset + (p.entry - p.p_vaddr);
  p.code = bytes + off;
  p.code_size = static_cast<std::size_t>(p.p_filesz - (p.entry - p.p_vaddr));
  out = p;
  return true;
}

// --- Minimal decoder: only the three instructions in this binary ---
enum class Op { kMovEdiImm32, kMovEaxImm32, kSyscall, kUnknown };

struct Instr {
  Op op = Op::kUnknown;
  std::uint32_t imm = 0;  // valid for the two MOVs
  std::size_t size = 0;   // bytes consumed; 0 means cannot decode
};

// BF imm32: mov edi, imm32 (5 bytes). B8 imm32: mov eax, imm32.
// 0F 05: syscall (2 bytes). Anything else is kUnknown, size 0.
inline Instr decode_one(const std::uint8_t* p, std::size_t remaining) {
  Instr out;
  if (p == nullptr || remaining == 0) return out;
  if (p[0] == 0xBF && remaining >= 5) {
    out.op = Op::kMovEdiImm32;
    out.imm = read_u32le(p + 1);
    out.size = 5;
    return out;
  }
  if (p[0] == 0xB8 && remaining >= 5) {
    out.op = Op::kMovEaxImm32;
    out.imm = read_u32le(p + 1);
    out.size = 5;
    return out;
  }
  if (p[0] == 0x0F && remaining >= 2 && p[1] == 0x05) {
    out.op = Op::kSyscall;
    out.size = 2;
    return out;
  }
  return out;
}

}  // namespace elf64
