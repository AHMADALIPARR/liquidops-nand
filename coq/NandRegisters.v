(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandRegisters: the 16-register file, R0 hard-wired to zero.
   Reads of R0 always return the zero word; writes to R0 are ignored
   (the read of R0 after any write is still zero). All lemmas are
   stated pointwise on bits, so no function extensionality is needed. *)
Require Import Bool Lia Arith.
Require Import NandBitVector.

Definition RegFile := nat -> Bits.

Definition reg_read (rf : RegFile) (r : nat) : Bits :=
  if Nat.eq_dec r 0 then zeroB else rf r.

Definition reg_write (rf : RegFile) (r : nat) (v : Bits) : RegFile :=
  fun r' => if Nat.eq_dec r' 0 then zeroB
            else if Nat.eq_dec r' r then v else rf r'.

(* R0 always reads zero. *)
Lemma reg_read_zero : forall rf i, reg_read rf 0 i = false.
Proof.
  intros rf i. unfold reg_read.
  destruct (Nat.eq_dec 0 0) as [_ | Hne]; [reflexivity | exfalso; apply Hne; reflexivity].
Qed.

(* Reading a register just written (other than R0) gives the value. *)
Lemma reg_read_write_same : forall rf r v,
  r <> 0 -> forall i, reg_read (reg_write rf r v) r i = v i.
Proof.
  intros rf r v Hr i. unfold reg_read, reg_write.
  destruct (Nat.eq_dec r 0) as [Heq | _]; [contradiction|].
  destruct (Nat.eq_dec r r) as [_ | Hne]; [reflexivity | exfalso; apply Hne; reflexivity].
Qed.

(* Reading any other register is unaffected by a write. *)
Lemma reg_read_write_other : forall rf r r' v,
  r' <> 0 -> r' <> r ->
  forall i, reg_read (reg_write rf r v) r' i = reg_read rf r' i.
Proof.
  intros rf r r' v Hr' Hne i. unfold reg_read, reg_write.
  destruct (Nat.eq_dec r' 0) as [Heq | _]; [contradiction|].
  destruct (Nat.eq_dec r' r) as [Heq | _]; [contradiction | reflexivity].
Qed.

(* A write to R0 changes no observable read. *)
Lemma reg_read_write_zero : forall rf v r,
  forall i, reg_read (reg_write rf 0 v) r i = reg_read rf r i.
Proof.
  intros rf v r i. unfold reg_read, reg_write.
  destruct (Nat.eq_dec r 0) as [Heq | Hne].
  - subst r. destruct (Nat.eq_dec 0 0) as [_ | Hc]; [reflexivity | exfalso; apply Hc; reflexivity].
  - destruct (Nat.eq_dec r 0) as [Heq | _]; [contradiction|].
    destruct (Nat.eq_dec r 0) as [Heq | _]; [contradiction | reflexivity].
Qed.

(* The zero word reads zero at every bit, after any write. *)
Lemma reg_read_zero_after_write : forall rf r v i,
  reg_read (reg_write rf r v) 0 i = false.
Proof. intros rf r v i. apply reg_read_zero. Qed.
