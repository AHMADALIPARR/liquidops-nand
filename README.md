# liquidops-nand

**Phase 11.D — Formal NAND ISA, NAND# language, multi-runtime verification**

A self-contained formalization and multi-implementation of a pure-NAND instruction set architecture together with a higher-level array language (NAND#) that lowers to it. The repository contains:

- A Haskell reference model and language implementation
- A freestanding C11 native metal core (zero dynamic allocation in the kernel)
- A Coq development proving decoding, refinement, invariants, termination, and functional completeness
- Explicit defect registration for historical vs current encodings and a latent arithmetic bug
- Differential test harnesses that keep the Haskell and C machines in lock-step
- A minimal ELF demonstration

License: **AGPL-3.0-only** (see `LICENSE`).

---

## Status (ledger updated 2026-12-03)

All items marked **VERIFIED** below have executed evidence recorded in `native/proof-obligations.txt`.

| ID | Item | Status |
|----|------|--------|
| V-01 | Haskell NAND kernel + cabal build | VERIFIED |
| V-02 | ISA conformance (nand-isa-run) | 30/30 |
| V-03 | Symbolic verification (nand-sym-run) | 18/18 |
| V-04 | Native C11 core (test_nand) | 27/27, no malloc in kernel |
| V-05 | Cross-runtime goldens (Haskell ↔ C) | identical |
| V-06 | NAND# language (parser → lowering → VM) | 30/30 + FSL checks |
| V-07 | C differential on lowered NAND# binaries | 16/16 identical |
| V-08 | Coq kernel (15 modules) | coqchk pass, zero axioms/sorry |
| V-09 | Minimal ELF exit(42) | 30/30 |
| V-10 | Historical defect registration + proofs | PROVED + CLOSED |
| V-11 | AddWords Coq + per-instruction step-diff | 21/21 identical |

---

## Architecture Overview

```
NAND# source
    │  (parser + type checker + evaluator)
    ▼
Typed IR / SSA-like (explicit shapes)
    │  (element-wise expansion, register allocation ≤ 16 regs)
    ▼
NAND ISA instruction list  ──►  binary encoding (16-bit LE words)
    │
    ├──► Haskell ISA VM          (src/LiquidOps/ISA.hs)
    ├──► Native C11 VM           (native/)
    └──► Coq model + extraction  (coq/)
```

### Current ISA (Phase 11.D)

- **Word format**: `OP[15:12] DST[11:8] A[7:4] B[3:0]` (4-bit opcode)
- **Opcodes**:
  - `0` NAND
  - `1` HALT
  - `2` LOAD
  - `3` STORE
  - `4` LDI
  - `5` JMP
  - `6` JZ
  - `7–F` trap
- **State**:
  - 16 × 32-bit registers (R0 hard-wired zero on write)
  - 65 536 × 16-bit memory cells
  - 16-bit PC
  - halted / trap flags
- LOAD/STORE compute `R[A] + imm4` and **trap** on out-of-range addresses (target left unchanged).
- NAND is bitwise: `~ (a & b)`.

A historical 3-bit-opcode Boolean machine (1-bit registers/memory) exists only as a forensic reference; the two encodings are deliberately kept distinct (see `defects/PH11D-ISA-001.md`).

### NAND# Language

Design rule (from `spec/nandsharp-language.txt`):

> Every NAND# expression reduces, through a finite sequence of pure transformations, to a finite sequence of NAND ISA instructions.
>
> `EVAL(e) = EXECUTE(LOWER(e))`

Supported constructs: `nand`, `not`, `and`, `or`, `xor`, `mux`, `reshape`, `transpose`, `reduce nand`, array literals, `let`, `emit`, `assert`. Rank-0 (scalar Bool) broadcasts. Lowering uses linear-scan register allocation (r1–r15; r0 reserved). Asserts lower to a JZ to an invalid-opcode trap word.

---

## Repository Layout

```
liquidops-nand/
├── LICENSE                          # AGPL-3.0-only
├── liquidops-nand.cabal             # Haskell package definition
├── README.md                        # this file
│
├── app/                             # Executable drivers
│   ├── Main.hs                      # liquidops-nand-run
│   ├── IsaMain.hs                   # nand-isa-run
│   ├── SymMain.hs                   # nand-sym-run
│   ├── NSharpMain.hs                # nand-sharp-run
│   ├── DefectMain.hs                # nand-defect-run (historical defects)
│   └── StepDiffMain.hs              # nand-stepdiff-run (Haskell side of step-diff)
│
├── src/LiquidOps/                   # Haskell library
│   ├── NAND.hs                      # Core Boolean / bit-vector primitives
│   ├── ISA.hs                       # Instruction encoding, machine, step, assembler
│   ├── Symbolic.hs                  # Symbolic execution helpers
│   ├── NANDSharp.hs                 # NAND# frontend + lowering
│   ├── FSL.hs                       # Formal specification language checks
│   ├── NandDag.hs                   # Faithful model of historical DAG (AddWords etc.)
│   ├── Anf.hs                       # Algebraic normal form over GF(2)
│   └── SymPath.hs                   # Path-condition symbolic execution
│
├── native/                          # Freestanding C11 metal core
│   ├── build.sh                     # Builds test_nand, nand_run, nand_stepdiff
│   ├── stepdiff.sh                  # Cross-runtime differential harness
│   ├── proof-obligations.txt        # Authoritative verification ledger
│   ├── nand_*.h / nand_*.c          # Codec, registers, memory, ALU, transition,
│   │                                # VM, assembler, disassembler, loader, run, stepdiff
│   └── test_nand.c                  # Unit + golden tests (27/27)
│
├── coq/                             # Formal development (Coq 8.18)
│   ├── NandBitVector.v
│   ├── NandBoolean.v
│   ├── NandEncoding.v / NandDecoding.v
│   ├── NandInstruction.v
│   ├── NandRegisters.v / NandMemory.v
│   ├── NandTransition.v
│   ├── NandInvariant.v              # MachineWF (R0 zero, bounds, …)
│   ├── NandCompleteness.v           # All 16 binary Boolean functions via NAND
│   ├── NandRefinement.v
│   ├── NandTermination.v
│   ├── NandExtraction.v
│   ├── NandAddWords.v               # Full-adder DAG + buggy vs corrected seed
│   ├── NandSerialization.v
│   ├── NandFermat.v / NandPocklington.v / …  # Number-theoretic support
│   ├── EulerTotient.v / MultiplicativeOrder.v / FermatNumbers.v / …
│   ├── CheckAx*.v                   # Assumption checkers
│   └── ADR*-RECEIPT.txt             # Audit receipts
│
├── spec/
│   ├── nandsharp-language.txt       # NAND# grammar + semantic rules + lowering overview
│   └── nandsharp-vm.fsl             # Formal specification language (addr_add etc.)
│
├── defects/
│   ├── PH11D-ISA-001.md             # Historical 3-bit vs current 4-bit encodings (CLOSED)
│   └── PH11D-GF-002.md              # AddWords carry seed is constantly true (CLOSED)
│
├── elf/                             # Minimal x86-64 ELF demonstration
│   ├── build.sh
│   ├── elf64.h                      # Strict header/phdr parser + static asserts
│   ├── exit42.asm / exit42_elf.h / pasted.elf
│   └── test_exit42_elf.cpp          # 30/30 checks
│
└── tests/
    ├── golden/                      # Spec-derived binary fixtures for ISA/C
    └── nsharp/                      # Lowered NAND# binaries for differential testing
```

---

## Building and Running

### Haskell (GHC ≥ 9.4 recommended)

```bash
cabal build all
cabal run liquidops-nand-run
cabal run nand-isa-run
cabal run nand-sym-run
cabal run nand-sharp-run
cabal run nand-defect-run
cabal run nand-stepdiff-run
```

All executables live under `app/` and are declared in `liquidops-nand.cabal`.

### Native C11

```bash
cd native
./build.sh          # builds test_nand, nand_run, nand_stepdiff and runs 27/27 tests
./stepdiff.sh       # optional full differential against Haskell
```

Requirements: a C11 compiler (`gcc` or `clang`). The core contains **no** `malloc`/`calloc`/`realloc`/`free`.

### Coq

```bash
cd coq
# clean rebuild of all modules (approximately 15 .v files)
coqc NandBitVector.v   # … or use a Makefile / dune if added later
coqchk <modules>       # expected: Closed under the global context, zero axioms
```

Extraction produces `nand_extracted.ml` (cross-check only; the admitted runtime is the C11 core).

### ELF demonstration

```bash
cd elf
./build.sh
./test_exit42_elf   # 30/30
```

---

## Key Design Decisions

1. **Two distinct machines**  
   The historical Boolean machine (3-bit opcode, 5-bit B field, 1-bit state) and the current word machine (4-bit opcode, 4-bit B, Word32/Word16) are deliberately kept separate. No merge is proposed. See `defects/PH11D-ISA-001.md` (CLOSED as architecture boundary).

2. **Trap on out-of-range memory**  
   LOAD/STORE trap and leave the target unchanged. The FSL currently specifies modular wrap for `addr_add`; this tension remains open as PO-010 and requires an owner call.

3. **Zero-allocation native core**  
   The C11 kernel never allocates. File I/O is confined to the documented loader interface.

4. **NAND# lowering is register-resident**  
   The current bounded lowering emits only register operations (no Load/Store). Memory-backed arrays are a documented future extension.

5. **Defects are registered and proved, not silently fixed**  
   PH11D-GF-002 (AddWords computes `a+b+1`) is fully proved in ANF, exhaustive execution, and Coq. The historical source is preserved. Any correction in the upstream C# repository is a separate decision outside this tree.

---

## Proof Obligations & Defects

Full text lives in `native/proof-obligations.txt`.

### Closed (2026-12-03)

| ID | Description | Resolution |
|----|-------------|------------|
| PO-001 | R0-invariant harness discrepancy | CLOSED — semantic obligation discharged by Coq (`NandInvariant.v` / MachineWF). Original harness never located. |
| PO-002 | Rust recovery | CLOSED earlier by owner direction. |
| PO-005 | Coq kernel cleanliness | CLOSED / VERIFIED. |
| PO-011 | GC port-out | CLOSED — tree is GC-free by construction. |
| PH11D-ISA-001 | Incompatible encodings | CLOSED — accepted as architecture boundary; no merge. |
| PH11D-GF-002 | AddWords carry seed | CLOSED — fully proved; upstream C# decision is out of scope. |

### Still Open

| ID | Description | Notes |
|----|-------------|-------|
| PO-003 | Intended processor target / metal ABI | Requires owner decision on target. |
| PO-004 | Original golden binary images | Current goldens are spec-derived. |
| PO-006 | Scheme symbolic reference engine | Future work. |
| PO-007 | OCaml compiler / netlist path | Future work. |
| PO-008 | SystemVerilog refinement | Future work. |
| PO-009 | Separate GFNAND grammar | NAND# grammar is supplied and implemented. |
| PO-010 | FSL `addr_add` wrap vs VM trap | **Needs explicit owner call.** |

---

## Provenance Notes

- Current ISA and NAND# grammar were user-supplied in the Phase 11.D chat.
- Historical encodings recovered from `sovereign-finance` C# ports of earlier Rust sources (sha256 provenance recorded in the defect files).
- All verification numbers in this README are taken from the executed ledger.
- No Rust, no Python, and no dynamic allocation appear in the admitted runtime paths of this repository.

---

## Contributing / Next Steps

Highest-value remaining items:

1. **Resolve PO-010** (wrap vs trap) by owner decision and update either the FSL or the VMs so the two specs agree.
2. Extend NAND# lowering with memory-backed arrays if desired.
3. Discharge remaining open POs (Scheme, OCaml, SystemVerilog, processor target) as separate work packages.
4. Optionally add a `Makefile` / Cabal test-suite integration.

When in doubt, the authoritative sources are:

1. `spec/nandsharp-language.txt` and `spec/nandsharp-vm.fsl`
2. `src/LiquidOps/ISA.hs` (executable semantics)
3. `native/proof-obligations.txt` (verification ledger)
4. The two files under `defects/`

---

*Ledger and README synchronized 2026-12-03.*
