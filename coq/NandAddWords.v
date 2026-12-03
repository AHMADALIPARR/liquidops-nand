(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandAddWords: ripple-carry arithmetic over NAND gates (PH11D-GF-002).
   The historical AddWords (NandDag.cs, port of gfnand nand_lowering.rs)
   seeds its carry chain with Nand(x, Not(x)) and comments it "constant
   false". It is constant TRUE: Nand(x, Not(x)) = ~(x & ~x) = true, so
   AddWords computes a + b + 1. This file proves that, proves the
   corrected seed And(x, Not(x)) is constant false, proves the
   ripple-carry value theorem, and evaluates the counterexample.
   The historical source is preserved, not edited; the correction is
   the explicit-carry-in AddWords (addWordsCinB in LiquidOps.NandDag). *)
Require Import Bool Lia Arith List.
Import ListNotations.
Require Import NandBoolean.

(* Bit as a number. *)
Definition b2n (b : bool) : nat := if b then 1 else 0.

(* One full adder, exactly as NandDag.FullAdder builds it:
   sum = Xor(Xor(a, b), cin); carry = Or(And(a, b), And(Xor(a, b), cin)). *)
Definition full_sum (a b cin : bool) : bool := xorb (xorb a b) cin.
Definition full_carry (a b cin : bool) : bool :=
  orb (andb a b) (andb (xorb a b) cin).

Lemma full_adder_correct : forall a b cin,
  b2n (full_sum a b cin) + 2 * b2n (full_carry a b cin)
  = b2n a + b2n b + b2n cin.
Proof. intros [] [] []; reflexivity. Qed.

(* Ripple-carry adder over LSB-first bit lists. The result carries one
   extra bit (the final carry-out), so the value theorem is exact.
   A length mismatch fails closed to []. *)
Fixpoint addList (a b : list bool) (cin : bool) : list bool :=
  match a, b with
  | [], [] => [cin]
  | x :: xs, y :: ys =>
      full_sum x y cin :: addList xs ys (full_carry x y cin)
  | _, _ => []
  end.

Fixpoint val (bs : list bool) : nat :=
  match bs with
  | [] => 0
  | b :: rest => b2n b + 2 * val rest
  end.

Lemma addList_val : forall a b cin, length a = length b ->
  val (addList a b cin) = val a + val b + b2n cin.
Proof.
  induction a as [| x xs IH]; intros b cin Hlen.
  - destruct b as [| y ys].
    + simpl. lia.
    + discriminate.
  - destruct b as [| y ys].
    + discriminate.
    + injection Hlen as Hlen'.
      cbn [addList val].
      rewrite (IH ys (full_carry x y cin) Hlen').
      pose proof (full_adder_correct x y cin) as Hfa.
      lia.
Qed.

(* The defective seed: Nand(x, Not(x)) is always true. *)
Lemma nand_not_self : forall x, nandb x (notb x) = true.
Proof. intros []; reflexivity. Qed.

Lemma buggy_seed_is_true : forall x, nandb x (notb x) = true.
Proof. exact nand_not_self. Qed.

(* The corrected seed: And(x, Not(x)) is always false. *)
Lemma and_not_self : forall x, andb x (notb x) = false.
Proof. intros []; reflexivity. Qed.

Lemma corrected_seed_is_false : forall x, andb x (notb x) = false.
Proof. exact and_not_self. Qed.

(* The buggy adder computes a + b + 1, by the value theorem. *)
Lemma addList_buggy_is_plus_one : forall a b, length a = length b ->
  val (addList a b true) = val a + val b + 1.
Proof.
  intros a b H. rewrite addList_val by exact H. reflexivity.
Qed.

(* The corrected adder (explicit carry-in 0) computes a + b. *)
Lemma addList_corrected_is_add : forall a b, length a = length b ->
  val (addList a b false) = val a + val b.
Proof.
  intros a b H. rewrite addList_val by exact H. simpl. lia.
Qed.

(* Counterexample, evaluated: AddWords(0, 0) = 1, not 0. *)
Lemma addList_zero_zero_buggy :
  val (addList [false; false; false; false]
               [false; false; false; false] true) = 1.
Proof. reflexivity. Qed.

Lemma addList_zero_zero_corrected :
  val (addList [false; false; false; false]
               [false; false; false; false] false) = 0.
Proof. reflexivity. Qed.
