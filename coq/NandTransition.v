(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandTransition: the deterministic machine transition.
   The transition mirrors native/nand_transition.c exactly:
   - if halted, the step is the identity;
   - otherwise the word at PC is fetched and PC increments (mod 65536)
     BEFORE execution, including on a trap;
   - NAND is bitwise; HALT sets halted; LOAD/STORE trap (and halt,
     target unchanged) when the effective address is out of range;
   - LDI zero-extends imm8; JMP takes PC from the register low 16
     bits; JZ tests the whole 32-bit register value;
   - opcodes 7..15 trap and halt.
   The transition is given twice: as a function [step] and as a
   relation [StepRel]. The two agree (soundness + functionality),
   which is the determinism theorem. *)
Require Import Bool Lia Arith.
Require Import NandBitVector.
Require Import NandRegisters.
Require Import NandMemory.
Require Import NandInstruction.
Require Import NandEncoding.

Record Machine : Type := mkMachine {
  regs : RegFile;
  mem : Mem;
  pc : nat;
  halted : bool;
  trap : bool
}.

(* PC increments before execution. *)
Definition inc_pc (m : Machine) : Machine :=
  {| regs := regs m; mem := mem m; pc := (pc m + 1) mod 65536;
     halted := halted m; trap := trap m |}.

(* Execute one decoded instruction on a machine whose PC has
   already been incremented. *)
Definition exec_instr (i : Instr) (m : Machine) : Machine :=
  match i with
  | INand d a b =>
      {| regs := reg_write (regs m) d (nandB (reg_read (regs m) a) (reg_read (regs m) b));
         mem := mem m; pc := pc m; halted := halted m; trap := trap m |}
  | IHalt =>
      {| regs := regs m; mem := mem m; pc := pc m; halted := true; trap := trap m |}
  | ILoad d a im =>
      let addr := bits_to_nat (reg_read (regs m) a) + im in
      if 65536 <=? addr then
        {| regs := regs m; mem := mem m; pc := pc m; halted := true; trap := true |}
      else
        {| regs := reg_write (regs m) d (ldiB (mem_read (mem m) addr));
           mem := mem m; pc := pc m; halted := halted m; trap := trap m |}
  | IStore d a im =>
      let addr := bits_to_nat (reg_read (regs m) a) + im in
      if 65536 <=? addr then
        {| regs := regs m; mem := mem m; pc := pc m; halted := true; trap := true |}
      else
        {| regs := regs m;
           mem := mem_write (mem m) addr (bits_to_nat (reg_read (regs m) d) mod 65536);
           pc := pc m; halted := halted m; trap := trap m |}
  | ILdi d im =>
      {| regs := reg_write (regs m) d (ldiB im);
         mem := mem m; pc := pc m; halted := halted m; trap := trap m |}
  | IJmp a =>
      {| regs := regs m; mem := mem m;
         pc := bits_to_nat (reg_read (regs m) a) mod 65536;
         halted := halted m; trap := trap m |}
  | IJz d a =>
      if bits_to_nat (reg_read (regs m) d) =? 0 then
        {| regs := regs m; mem := mem m;
           pc := bits_to_nat (reg_read (regs m) a) mod 65536;
           halted := halted m; trap := trap m |}
      else m
  | IInvalid _ _ _ _ =>
      {| regs := regs m; mem := mem m; pc := pc m; halted := true; trap := true |}
  end.

Definition step (m : Machine) : Machine :=
  if halted m then m
  else exec_instr (decode (mem_read (mem m) (pc m))) (inc_pc m).

(* The relational view of the same transition. *)
Definition StepRel (m m' : Machine) : Prop :=
  (halted m = true /\ m' = m)
  \/ (exists i, decode (mem_read (mem m) (pc m)) = i
              /\ halted m = false
              /\ m' = exec_instr i (inc_pc m)).

Lemma step_halted : forall m, halted m = true -> step m = m.
Proof. intros m H. unfold step. rewrite H. reflexivity. Qed.

Lemma step_not_halted : forall m, halted m = false ->
  step m = exec_instr (decode (mem_read (mem m) (pc m))) (inc_pc m).
Proof. intros m H. unfold step. rewrite H. reflexivity. Qed.

(* Soundness: the function always takes a related step. *)
Lemma step_rel_sound : forall m, StepRel m (step m).
Proof.
  intros m. unfold StepRel.
  destruct (halted m) eqn:Hh.
  - left. split; [reflexivity | apply step_halted; exact Hh].
  - right. exists (decode (mem_read (mem m) (pc m))).
    split; [reflexivity | split; [reflexivity | apply step_not_halted; exact Hh]].
Qed.

(* Functionality: the relation determines the next machine.
   This is determinism. *)
Lemma step_rel_functional : forall m m', StepRel m m' -> m' = step m.
Proof.
  intros m m' H. unfold StepRel in H.
  destruct H as [[Hh Hm] | [i [Hdec [Hh Hm]]]].
  - rewrite Hm. symmetry. rewrite (step_halted m Hh). reflexivity.
  - rewrite Hm. symmetry. rewrite (step_not_halted m Hh). rewrite Hdec. reflexivity.
Qed.

Lemma step_deterministic : forall m m1 m2,
  StepRel m m1 -> StepRel m m2 -> m1 = m2.
Proof.
  intros m m1 m2 H1 H2.
  rewrite (step_rel_functional m m1 H1).
  rewrite (step_rel_functional m m2 H2).
  reflexivity.
Qed.

(* The program counter stays in range.
   Note: only [cbn [exec_instr]] is used here, never [simpl].
   [simpl] unfolds mem_read/ldiB inside the records and tries to
   evaluate comparisons against the 65536 literal, which overflows
   the stack; [cbn] with a whitelist leaves those folded, and the
   record projections are closed by conversion ([exact]/[reflexivity]). *)
Lemma exec_pc_bound : forall i m, pc m < 65536 -> pc (exec_instr i m) < 65536.
Proof.
  intros i m H.
  destruct i as [d a b| |d a im|d a im|d im|a|d a|op d a b]; cbn [exec_instr].
  - exact H.
  - exact H.
  - destruct (65536 <=? bits_to_nat (reg_read (regs m) a) + im) eqn:E; exact H.
  - destruct (65536 <=? bits_to_nat (reg_read (regs m) a) + im) eqn:E; exact H.
  - exact H.
  - apply Nat.mod_upper_bound. discriminate.
  - destruct (bits_to_nat (reg_read (regs m) d) =? 0) eqn:E.
    + apply Nat.mod_upper_bound. discriminate.
    + exact H.
  - exact H.
Qed.

Lemma step_pc_bound : forall m, pc m < 65536 -> pc (step m) < 65536.
Proof.
  intros m H. destruct (halted m) eqn:Hh.
  - rewrite (step_halted m Hh). exact H.
  - rewrite (step_not_halted m Hh).
    apply exec_pc_bound.
    apply Nat.mod_upper_bound. discriminate.
Qed.

(* The trap flag is sticky: once set, no step clears it. *)
Lemma exec_trap_mono : forall i m, trap m = true -> trap (exec_instr i m) = true.
Proof.
  intros i m H.
  destruct i as [d a b| |d a im|d a im|d im|a|d a|op d a b]; cbn [exec_instr].
  - exact H.
  - exact H.
  - destruct (65536 <=? bits_to_nat (reg_read (regs m) a) + im) eqn:E;
      [reflexivity | exact H].
  - destruct (65536 <=? bits_to_nat (reg_read (regs m) a) + im) eqn:E;
      [reflexivity | exact H].
  - exact H.
  - exact H.
  - destruct (bits_to_nat (reg_read (regs m) d) =? 0) eqn:E; exact H.
  - reflexivity.
Qed.

Lemma step_trap_mono : forall m, trap m = true -> trap (step m) = true.
Proof.
  intros m H. destruct (halted m) eqn:Hh.
  - rewrite (step_halted m Hh). exact H.
  - rewrite (step_not_halted m Hh). apply exec_trap_mono. exact H.
Qed.

Lemma step_halted_stable : forall m, halted m = true -> halted (step m) = true.
Proof.
  intros m H. rewrite (step_halted m H). exact H.
Qed.

(* A halted machine never moves again. *)
Lemma step_halted_idem : forall m, halted m = true -> step (step m) = step m.
Proof.
  intros m H. rewrite (step_halted m H). rewrite (step_halted m H). reflexivity.
Qed.
