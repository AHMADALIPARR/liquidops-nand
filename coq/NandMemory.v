(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandMemory: 64K cells of 16-bit values, with the address rule.
   A cell holds a natural < 65536 when the memory is well-formed.
   [addr_add] is the raw sum base + imm; the machine checks the sum
   against 65536 and traps instead of accessing out of range. The FSL
   refinement spec instead wraps the sum modulo 65536 -- that is
   PO-010, an open owner decision, and it is NOT what this file proves.
   [addr_add_wrap] records the FSL formula so the divergence is
   explicit and checkable, and [addr_add_trap_case] states exactly
   where the two disagree. *)
Require Import Bool Lia Arith.
Require Import NandBitVector.

Definition Mem := nat -> nat.

Definition mem_wf (m : Mem) : Prop :=
  forall a, a < 65536 -> m a < 65536.

Definition mem_read (m : Mem) (a : nat) : nat := m a.

Definition mem_write (m : Mem) (a v : nat) : Mem :=
  fun a' => if Nat.eq_dec a' a then v else m a'.

(* Raw address sum, as the machine computes it before the bounds check. *)
Definition addr_add (base imm : nat) : nat := base + imm.

(* The FSL formula (spec/nandsharp-vm.fsl): wrap modulo 65536.
   Recorded here for the PO-010 comparison only; the machine below
   traps on out-of-range addresses instead of wrapping. *)
Definition addr_add_wrap (base imm : nat) : nat := (base + imm) mod 65536.

(* The two disagree exactly when the raw sum leaves the address space. *)
Lemma addr_add_trap_case : forall base imm,
  imm < 16 -> 65536 <= base + imm ->
  addr_add_wrap base imm <> base + imm.
Proof.
  intros base imm Himm Hge.
  unfold addr_add_wrap.
  assert (Hmod : (base + imm) mod 65536 < 65536).
  { apply Nat.mod_upper_bound. discriminate. }
  lia.
Qed.

Lemma addr_add_wrap_in_range : forall base imm,
  imm < 16 -> base + imm < 65536 ->
  addr_add_wrap base imm = base + imm.
Proof.
  intros base imm Himm Hlt.
  unfold addr_add_wrap. apply Nat.mod_small. exact Hlt.
Qed.

(* In-range addresses agree; out-of-range ones are exactly the trap cases. *)
Lemma addr_add_in_or_out : forall base imm,
  imm < 16 -> base + imm < 65536 \/ 65536 <= base + imm.
Proof. intros base imm _. lia. Qed.

(* Load after store, same address. *)
Lemma mem_read_write_same : forall m a v,
  mem_read (mem_write m a v) a = v.
Proof.
  intros m a v. unfold mem_read, mem_write.
  destruct (Nat.eq_dec a a) as [_ | Hne]; [reflexivity | exfalso; apply Hne; reflexivity].
Qed.

(* Load after store, different address. *)
Lemma mem_read_write_other : forall m a a' v,
  a' <> a -> mem_read (mem_write m a v) a' = mem_read m a'.
Proof.
  intros m a a' v Hne. unfold mem_read, mem_write.
  destruct (Nat.eq_dec a' a) as [Heq | _]; [contradiction | reflexivity].
Qed.

(* Well-formedness is preserved by writes of 16-bit values. *)
Lemma mem_wf_write : forall m a v,
  mem_wf m -> v < 65536 -> mem_wf (mem_write m a v).
Proof.
  intros m a v Hwf Hv a' Ha'. unfold mem_write.
  destruct (Nat.eq_dec a' a) as [_ | _]; [exact Hv | apply Hwf; exact Ha'].
Qed.
