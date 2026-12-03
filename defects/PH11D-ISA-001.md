SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001

# PH11D-ISA-001: Incompatible ISA encodings

Status: REGISTERED (2026-12-02). The two machines are distinct
architectures and must remain distinct. No merge is proposed.

## The two encodings

Historical (sovereign-finance
`devflow-finance-twin-csharp/src/DevflowFinanceTwin/NandVm.cs`,
port of `he-binary-functor/nand-architecture/rust/src/lib.rs`,
sha256 a4797e039f100c1b2b5b757949a42e8f81b024047ef0e7efd14d8b524a833688):

    word: OP[15:13] DST[12:9] A[8:5] B[4:0]   (3-bit opcode, 5-bit B)
    opcodes: Nand=0b000, Load=0b001, Store=0b010, JmpZ=0b011, Halt=0b111
             (0b100, 0b101, 0b110 invalid: Decode throws)
    state: Regs bool[16], Memory bool[65536] (single bits)
    Load:  Regs[Dst] = Memory[SrcB]            (address 0..31 only)
    Store: Memory[SrcB] = Regs[SrcA]
    JmpZ:  if !Regs[SrcA] then Pc = SrcB       (target 0..31)
    Pc >= rom.Length halts; no trap state.

Current (Phase 11.D, user-supplied NAND ISA, `src/LiquidOps/ISA.hs`):

    word: OP[15:12] DST[11:8] A[7:4] B[3:0]   (4-bit opcode, 4-bit B)
    opcodes: NAND=0, HALT=1, LOAD=2, STORE=3, LDI=4, JMP=5, JZ=6,
             7-F trap
    state: Regs Word32[16] (R0 hard-wired 0), Memory Word16[65536]
    LOAD:  R[Dst] = MEM[R[A] + imm4], trap out of range
    STORE: MEM[R[A] + imm4] = R[Dst], trap out of range
    JZ:    if R[Dst]==0 then PC = R[A] (16-bit target)

## Evidence (nand-defect-run, `app/DefectMain.hs`, section 4)

Same word, historical decode vs current decode (7 of 8 probes differ;
only the zero word agrees):

    0x0000  hist=HINand 0 0 0   current=Nand 0 0 0        (same fields)
    0x0020  hist=HINand 0 1 0   current=Nand 0 2 0        (DIFFER)
    0x0800  hist=HINand 4 0 0   current=Nand 8 0 0        (DIFFER)
    0x1000  hist=HINand 8 0 0   current=Halt              (DIFFER)
    0x2000  hist=HILoad 0 0     current=Load 0 0 0        (DIFFER)
    0x6000  hist=HIJmpZ 0 0     current=Jz 0 0            (DIFFER)
    0xe000  hist=HIHalt         current=Invalid op=14     (DIFFER)
    0xffff  hist=HIHalt         current=Invalid op=15     (DIFFER)

Field-level cause: the opcode field is 3 bits wide at [15:13] in the
historical machine and 4 bits wide at [15:12] in the current machine,
and B is 5 bits wide in the historical machine and 4 bits wide in the
current machine. Any word with bit 12 set, or with B >= 16, decodes
differently. The state models also differ (1-bit registers/memory vs
32-bit registers / 16-bit memory cells), so no program is portable
between the two machines even where a mnemonic matches.

## Consequences

- The native metal port (item 4) ports the CURRENT (Haskell, 4-bit)
  machine semantics only. The historical machine is a reference and
  forensic artifact, never a port target.
- The historical 9-NAND full-adder ROM (`NandAlu.BuildFullAdderRom`)
  runs only on the historical VM; verified 8/8 input combinations in
  `nand-defect-run` section 5.
- No GFNAND grammar is inferred from either encoding. The grammar
  question (PO-009) is unchanged and still open.

## Provenance

C# files read from sovereign-finance origin/main 5e3e3ff (verified
identical to the phase-11b worktree copies at 29d1939; no diff).
The Rust originals are not on disk; the sha256 records above are the
provenance as embedded in the C# file headers, not independently
verified against the originals.
