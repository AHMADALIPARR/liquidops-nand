(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandBitVector: 32-bit register values as bit functions.
   A register value is a function [Bits := nat -> bool] giving bit i.
   Only bits 0..31 are significant; two values are equal as 32-bit words
   when they agree on those bits ([eq32]). NAND is pointwise, so bit 0 of
   a NAND is the language-level NAND of the bit 0s -- the exact bridge
   the NAND# lowering relies on (Bool rides on bit 0).
   The machine's register file is 32-bit: there are no bits above 31,
   so no well-formedness predicate is needed on [Bits] themselves. *)
Require Import Bool Lia Arith.
Require Import NandBoolean.

Definition Bits := nat -> bool.

(* 32-bit extensional equality. *)
Definition eq32 (f g : Bits) : Prop := forall i, i < 32 -> f i = g i.

Lemma eq32_refl : forall f, eq32 f f.
Proof. intros f i _. reflexivity. Qed.

Lemma eq32_sym : forall f g, eq32 f g -> eq32 g f.
Proof. intros f g H i Hi. symmetry. apply H. exact Hi. Qed.

Lemma eq32_trans : forall f g h, eq32 f g -> eq32 g h -> eq32 f h.
Proof. intros f g h H1 H2 i Hi. rewrite (H1 i Hi). apply H2. exact Hi. Qed.

(* Bit i of a natural, by division. *)
Definition bitOf (n i : nat) : bool := Nat.odd (n / 2 ^ i).

Lemma bitOf_0 : forall n, bitOf n 0 = Nat.odd n.
Proof. intros n. unfold bitOf. rewrite Nat.pow_0_r. rewrite Nat.div_1_r. reflexivity. Qed.

Lemma bitOf_zero : forall i, bitOf 0 i = false.
Proof.
  intros i. unfold bitOf.
  rewrite Nat.Div0.div_0_l by (apply Nat.pow_nonzero; lia).
  reflexivity.
Qed.

(* Pointwise NAND on bit functions. *)
Definition nandB (f g : Bits) : Bits := fun i => nandb (f i) (g i).

(* The zero word: every bit false. *)
Definition zeroB : Bits := fun _ => false.

(* An 8-bit immediate, zero-extended, as a bit function. *)
Definition ldiB (n : nat) : Bits := fun i => bitOf n i.

Lemma nandB_bit0 : forall f g, nandB f g 0 = nandb (f 0) (g 0).
Proof. reflexivity. Qed.

Lemma nandB_congr : forall f f' g g',
  eq32 f f' -> eq32 g g' -> eq32 (nandB f g) (nandB f' g').
Proof.
  intros f f' g g' Hf Hg i Hi.
  unfold nandB. rewrite (Hf i Hi). rewrite (Hg i Hi). reflexivity.
Qed.

Lemma zeroB_bit : forall i, zeroB i = false.
Proof. reflexivity. Qed.

Lemma ldiB_bit0 : forall n, ldiB n 0 = Nat.odd n.
Proof. intros n. apply bitOf_0. Qed.

Lemma ldiB_zero : forall i, ldiB 0 i = false.
Proof. intros i. apply bitOf_zero. Qed.

(* Convert a bit function back to a natural, reading bits 0..31. *)
Fixpoint bits_to_nat_aux (f : Bits) (n : nat) : nat :=
  match n with
  | 0 => 0
  | S k => (if f k then 2 ^ k else 0) + bits_to_nat_aux f k
  end.

Definition bits_to_nat (f : Bits) : nat := bits_to_nat_aux f 32.

Lemma bits_to_nat_zero : bits_to_nat zeroB = 0.
Proof. reflexivity. Qed.

(* A register value is zero exactly when its numeric reading is zero.
   Only the forward direction is needed by the JZ rule. *)
Lemma bits_to_nat_zero_iff : forall f,
  (forall i, i < 32 -> f i = false) -> bits_to_nat f = 0.
Proof.
  intros f Hf. unfold bits_to_nat.
  assert (Haux : forall n, n <= 32 ->
    (forall i, i < n -> f i = false) -> bits_to_nat_aux f n = 0).
  { induction n as [| n IH]; intros Hn Hf'.
    - reflexivity.
    - simpl. rewrite (Hf' n) by lia. simpl.
      assert (Hn32 : n <= 32) by lia.
      assert (Hf'n : forall i, i < n -> f i = false) by (intros i Hi; apply Hf'; lia).
      rewrite (IH Hn32 Hf'n). reflexivity. }
  apply Haux; [lia | exact Hf].
Qed.
