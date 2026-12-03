(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandTermination: bounded runs.
   The machine is run with explicit fuel: [run n m] performs at most
   n transitions. A halted machine never moves again, a HALT
   instruction halts in one step, runs compose (run_add), and once
   a run has halted, more fuel changes nothing. There is no claim
   here that an arbitrary program halts — that would be false.
   Termination is the fuel bound plus the halt stability. *)
Require Import Bool Lia Arith.
Require Import NandBitVector.
Require Import NandRegisters.
Require Import NandMemory.
Require Import NandInstruction.
Require Import NandEncoding.
Require Import NandTransition.
Require Import NandInvariant.

Fixpoint run (n : nat) (m : Machine) : Machine :=
  match n with
  | 0 => m
  | S n' => if halted m then m else run n' (step m)
  end.

Lemma run_halted : forall n m, halted m = true -> run n m = m.
Proof.
  induction n as [|n IH]; intros m H.
  - reflexivity.
  - cbn [run]. rewrite H. reflexivity.
Qed.

Lemma run_S_not_halted : forall n m,
  halted m = false -> run (S n) m = run n (step m).
Proof.
  intros n m H. cbn [run]. rewrite H. reflexivity.
Qed.

Lemma run_wf : forall n m, MachineWF m -> MachineWF (run n m).
Proof.
  induction n as [|n IH]; intros m Hwf.
  - exact Hwf.
  - cbn [run]. destruct (halted m) eqn:Hh.
    + exact Hwf.
    + apply IH. apply step_wf. exact Hwf.
Qed.

(* A HALT instruction halts the machine in one step. *)
Lemma halt_after_one : forall m,
  halted m = false ->
  decode (mem_read (mem m) (pc m)) = IHalt ->
  halted (step m) = true.
Proof.
  intros m Hh Hdec.
  rewrite (step_not_halted m Hh). rewrite Hdec.
  cbn [exec_instr]. reflexivity.
Qed.

Lemma halt_after_one_run : forall m,
  halted m = false ->
  decode (mem_read (mem m) (pc m)) = IHalt ->
  halted (run 1 m) = true.
Proof.
  intros m Hh Hdec.
  assert (Hrun : run 1 m = step m).
  { cbn [run]. rewrite Hh. reflexivity. }
  rewrite Hrun. apply halt_after_one; assumption.
Qed.

(* Runs compose. *)
Lemma run_add : forall n k m, run (n + k) m = run k (run n m).
Proof.
  induction n as [|n IH]; intros k m.
  - reflexivity.
  - replace (S n + k) with (S (n + k)) by lia.
    cbn [run]. destruct (halted m) eqn:Hh.
    + rewrite (run_halted k m Hh). reflexivity.
    + rewrite IH. reflexivity.
Qed.

(* Once halted, more fuel changes nothing. *)
Lemma run_stable_after_halt : forall n k m,
  halted (run n m) = true -> run (n + k) m = run n m.
Proof.
  intros n k m H. rewrite run_add. rewrite (run_halted k (run n m) H). reflexivity.
Qed.

(* A run of n steps from a well-formed machine stays well-formed
   and stays in range, for any fuel. *)
Lemma run_pc_bound : forall n m,
  pc m < 65536 -> pc (run n m) < 65536.
Proof.
  induction n as [|n IH]; intros m H.
  - exact H.
  - cbn [run]. destruct (halted m) eqn:Hh.
    + exact H.
    + apply IH. apply step_pc_bound. exact H.
Qed.
