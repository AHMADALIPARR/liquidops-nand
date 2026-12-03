(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandRefinement: the concrete machine refines the abstract
   Boolean machine.
   The abstract state is bit 0 of each register. A NAND step on the
   concrete machine computes exactly the NAND of the abstract bits
   at the destination (for d <> 0) and leaves every other register's
   abstract bit alone; writing to R0 leaves it zero, which is why
   the d = 0 case is a separate lemma, not part of the bridge.
   LDI and LOAD have the same shape (bit 0 is the oddness of the
   loaded value), and JZ takes its branch exactly when the tested
   register's whole 32-bit value is zero. *)
Require Import Bool Lia Arith.
Require Import NandBoolean.
Require Import NandBitVector.
Require Import NandRegisters.
Require Import NandMemory.
Require Import NandInstruction.
Require Import NandEncoding.
Require Import NandTransition.
Require Import NandInvariant.

(* The abstract state: bit 0 of each register. *)
Definition abstract (m : Machine) : nat -> bool :=
  fun r => reg_read (regs m) r 0.

(* A NAND step computes the NAND of the abstract operand bits. *)
Lemma step_nand_bit0 : forall m d a b,
  halted m = false -> d <> 0 ->
  decode (mem_read (mem m) (pc m)) = INand d a b ->
  reg_read (regs (step m)) d 0
  = nandb (reg_read (regs m) a 0) (reg_read (regs m) b 0).
Proof.
  intros m d a b Hh Hd Hdec.
  rewrite (step_not_halted m Hh). rewrite Hdec.
  cbn [exec_instr regs pc].
  rewrite (reg_read_write_same (regs (inc_pc m)) d
    (nandB (reg_read (regs (inc_pc m)) a) (reg_read (regs (inc_pc m)) b)) Hd 0).
  reflexivity.
Qed.

(* Writing a NAND result to R0 leaves R0 zero. *)
Lemma step_nand_bit0_zero : forall m a b,
  halted m = false ->
  decode (mem_read (mem m) (pc m)) = INand 0 a b ->
  reg_read (regs (step m)) 0 0 = false.
Proof.
  intros m a b Hh Hdec.
  rewrite (step_not_halted m Hh). rewrite Hdec.
  cbn [exec_instr regs pc]. apply reg_read_zero_after_write.
Qed.

(* A NAND step leaves every other register's abstract bit alone. *)
Lemma step_nand_other_bit0 : forall m d a b r,
  halted m = false -> d <> 0 -> r <> d ->
  decode (mem_read (mem m) (pc m)) = INand d a b ->
  reg_read (regs (step m)) r 0 = reg_read (regs m) r 0.
Proof.
  intros m d a b r Hh Hd Hrd Hdec.
  rewrite (step_not_halted m Hh). rewrite Hdec.
  cbn [exec_instr regs pc].
  destruct (Nat.eq_dec r 0) as [-> | Hr0].
  - rewrite reg_read_zero_after_write. symmetry. apply reg_read_zero.
  - rewrite (reg_read_write_other (regs (inc_pc m)) d r
      (nandB (reg_read (regs (inc_pc m)) a) (reg_read (regs (inc_pc m)) b))
      Hr0 Hrd 0).
    reflexivity.
Qed.

(* The abstract NAND step: destination gets the NAND, the rest is
   unchanged. This is the instruction-level refinement. *)
Lemma refinement_nand : forall m d a b,
  halted m = false -> d <> 0 ->
  decode (mem_read (mem m) (pc m)) = INand d a b ->
  abstract (step m) d = nandb (abstract m a) (abstract m b)
  /\ (forall r, r <> d -> abstract (step m) r = abstract m r).
Proof.
  intros m d a b Hh Hd Hdec. unfold abstract. split.
  - apply step_nand_bit0; assumption.
  - intros r Hrd. apply (step_nand_other_bit0 m d a b r Hh Hd Hrd Hdec).
Qed.

(* An LDI step loads the oddness of the immediate into bit 0. *)
Lemma step_ldi_bit0 : forall m d im,
  halted m = false -> d <> 0 ->
  decode (mem_read (mem m) (pc m)) = ILdi d im ->
  reg_read (regs (step m)) d 0 = Nat.odd im.
Proof.
  intros m d im Hh Hd Hdec.
  rewrite (step_not_halted m Hh). rewrite Hdec.
  cbn [exec_instr regs pc].
  rewrite (reg_read_write_same (regs (inc_pc m)) d (ldiB im) Hd 0).
  apply ldiB_bit0.
Qed.

(* An in-range LOAD step loads the oddness of the cell into bit 0. *)
Lemma step_load_bit0 : forall m d a im,
  halted m = false -> d <> 0 ->
  decode (mem_read (mem m) (pc m)) = ILoad d a im ->
  bits_to_nat (reg_read (regs m) a) + im < 65536 ->
  reg_read (regs (step m)) d 0
  = Nat.odd (mem_read (mem m) (bits_to_nat (reg_read (regs m) a) + im)).
Proof.
  intros m d a im Hh Hd Hdec Hlt.
  rewrite (step_not_halted m Hh). rewrite Hdec.
  cbn [exec_instr regs pc].
  assert (Hb : (65536 <=? bits_to_nat (reg_read (regs (inc_pc m)) a) + im) = false).
  { apply Nat.leb_gt. exact Hlt. }
  rewrite Hb. cbn [regs].
  rewrite (reg_read_write_same (regs (inc_pc m)) d
    (ldiB (mem_read (mem (inc_pc m))
       (bits_to_nat (reg_read (regs (inc_pc m)) a) + im))) Hd 0).
  apply ldiB_bit0.
Qed.

(* JZ takes the branch exactly when the tested register is zero. *)
Lemma step_jz_taken : forall m d a,
  halted m = false ->
  decode (mem_read (mem m) (pc m)) = IJz d a ->
  bits_to_nat (reg_read (regs m) d) = 0 ->
  pc (step m) = bits_to_nat (reg_read (regs m) a) mod 65536.
Proof.
  intros m d a Hh Hdec Hz.
  rewrite (step_not_halted m Hh). rewrite Hdec.
  cbn [exec_instr regs pc].
  assert (Hb : (bits_to_nat (reg_read (regs (inc_pc m)) d) =? 0) = true).
  { apply Nat.eqb_eq. exact Hz. }
  rewrite Hb. reflexivity.
Qed.

Lemma step_jz_not_taken : forall m d a,
  halted m = false ->
  decode (mem_read (mem m) (pc m)) = IJz d a ->
  bits_to_nat (reg_read (regs m) d) <> 0 ->
  pc (step m) = (pc m + 1) mod 65536.
Proof.
  intros m d a Hh Hdec Hnz.
  rewrite (step_not_halted m Hh). rewrite Hdec.
  cbn [exec_instr regs pc].
  assert (Hb : (bits_to_nat (reg_read (regs (inc_pc m)) d) =? 0) = false).
  { apply Nat.eqb_neq. exact Hnz. }
  rewrite Hb. reflexivity.
Qed.
