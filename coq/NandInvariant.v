(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandInvariant: the machine invariants.
   MachineWF is three facts together: the PC is in range, every
   memory cell holds a 16-bit value, and R0 reads zero at every bit.
   Each is preserved by every instruction and by the step, and a
   trap leaves its target unchanged (a LOAD trap leaves the registers
   alone; a STORE trap leaves memory alone). This is the state half
   of the discrepancy the migration spec registers as PO-001: the
   zero-register property is a STATE invariant over runs, proved
   here, not an opcode property. *)
Require Import Bool Lia Arith.
Require Import NandBitVector.
Require Import NandRegisters.
Require Import NandMemory.
Require Import NandInstruction.
Require Import NandEncoding.
Require Import NandTransition.

Definition MachineWF (m : Machine) : Prop :=
  pc m < 65536
  /\ mem_wf (mem m)
  /\ (forall i, reg_read (regs m) 0 i = false).

Lemma exec_mem_wf : forall i m,
  mem_wf (mem m) -> mem_wf (mem (exec_instr i m)).
Proof.
  intros i m H.
  destruct i as [d a b| |d a im|d a im|d im|a|d a|op d a b]; cbn [exec_instr].
  - exact H.
  - exact H.
  - destruct (65536 <=? bits_to_nat (reg_read (regs m) a) + im) eqn:E; exact H.
  - destruct (65536 <=? bits_to_nat (reg_read (regs m) a) + im) eqn:E.
    + exact H.
    + apply mem_wf_write; [exact H | apply Nat.mod_upper_bound; discriminate].
  - exact H.
  - exact H.
  - destruct (bits_to_nat (reg_read (regs m) d) =? 0) eqn:E; exact H.
  - exact H.
Qed.

Lemma exec_r0_zero : forall i m,
  (forall i0, reg_read (regs m) 0 i0 = false) ->
  forall i0, reg_read (regs (exec_instr i m)) 0 i0 = false.
Proof.
  intros i m H i0.
  destruct i as [d a b| |d a im|d a im|d im|a|d a|op d a b]; cbn [exec_instr].
  - apply reg_read_zero_after_write.
  - exact (H i0).
  - destruct (65536 <=? bits_to_nat (reg_read (regs m) a) + im) eqn:E.
    + exact (H i0).
    + apply reg_read_zero_after_write.
  - exact (H i0).
  - apply reg_read_zero_after_write.
  - exact (H i0).
  - destruct (bits_to_nat (reg_read (regs m) d) =? 0) eqn:E; exact (H i0).
  - exact (H i0).
Qed.

Lemma exec_wf : forall i m, MachineWF m -> MachineWF (exec_instr i m).
Proof.
  intros i m [Hpc [Hmem Hr0]].
  unfold MachineWF. split; [| split].
  - apply exec_pc_bound. exact Hpc.
  - apply exec_mem_wf. exact Hmem.
  - apply exec_r0_zero. exact Hr0.
Qed.

Lemma inc_pc_wf : forall m, MachineWF m -> MachineWF (inc_pc m).
Proof.
  intros m [Hpc [Hmem Hr0]].
  unfold MachineWF, inc_pc. split; [| split].
  - apply Nat.mod_upper_bound. discriminate.
  - exact Hmem.
  - exact Hr0.
Qed.

Lemma step_wf : forall m, MachineWF m -> MachineWF (step m).
Proof.
  intros m H. destruct (halted m) eqn:Hh.
  - rewrite (step_halted m Hh). exact H.
  - rewrite (step_not_halted m Hh).
    apply exec_wf. apply inc_pc_wf. exact H.
Qed.

(* A LOAD trap leaves the registers unchanged. *)
Lemma exec_load_trap_regs : forall m d a im,
  65536 <= bits_to_nat (reg_read (regs m) a) + im ->
  regs (exec_instr (ILoad d a im) m) = regs m.
Proof.
  intros m d a im H.
  assert (Hb : (65536 <=? bits_to_nat (reg_read (regs m) a) + im) = true).
  { apply Nat.leb_le. exact H. }
  cbn [exec_instr]. rewrite Hb. reflexivity.
Qed.

(* A STORE trap leaves memory unchanged. *)
Lemma exec_store_trap_mem : forall m d a im,
  65536 <= bits_to_nat (reg_read (regs m) a) + im ->
  mem (exec_instr (IStore d a im) m) = mem m.
Proof.
  intros m d a im H.
  assert (Hb : (65536 <=? bits_to_nat (reg_read (regs m) a) + im) = true).
  { apply Nat.leb_le. exact H. }
  cbn [exec_instr]. rewrite Hb. reflexivity.
Qed.

(* A trap step leaves both the registers and memory unchanged
   when the trapped instruction is a LOAD or a STORE. *)
Lemma step_trap_load_regs : forall m d a im,
  halted m = false ->
  decode (mem_read (mem m) (pc m)) = ILoad d a im ->
  65536 <= bits_to_nat (reg_read (regs m) a) + im ->
  regs (step m) = regs m.
Proof.
  intros m d a im Hh Hdec Haddr.
  rewrite (step_not_halted m Hh). rewrite Hdec.
  transitivity (regs (inc_pc m)).
  - apply exec_load_trap_regs. exact Haddr.
  - reflexivity.
Qed.

Lemma step_trap_store_mem : forall m d a im,
  halted m = false ->
  decode (mem_read (mem m) (pc m)) = IStore d a im ->
  65536 <= bits_to_nat (reg_read (regs m) a) + im ->
  mem (step m) = mem m.
Proof.
  intros m d a im Hh Hdec Haddr.
  rewrite (step_not_halted m Hh). rewrite Hdec.
  transitivity (mem (inc_pc m)).
  - apply exec_store_trap_mem. exact Haddr.
  - reflexivity.
Qed.
