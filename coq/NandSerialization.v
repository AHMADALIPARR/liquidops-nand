(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandSerialization: little-endian byte serialization of 16-bit words.
   The C codec (native/nand_codec.c) serializes words little-endian;
   this file is the Coq counterpart: a word is two bytes, low byte
   first, and the round-trip is exact for words below 256 * 256.
   The bound is written 256 * 256 (not 65536): lia cannot evaluate the
   nat literal 65536 (opaque of_num_uint), while 256 is unary and lia
   handles it. mul256_256 records that 256 * 256 is 65536. *)
Require Import Bool Lia Arith List.
Import ListNotations.

Definition byte_lo (w : nat) : nat := w mod 256.
Definition byte_hi (w : nat) : nat := (w / 256) mod 256.

Definition word_to_bytes (w : nat) : list nat := [byte_lo w; byte_hi w].

Definition bytes_to_word (bs : list nat) : nat :=
  match bs with
  | [lo; hi] => lo + 256 * hi
  | _ => 0
  end.

Lemma pow2_8 : 2 ^ 8 = 256.
Proof. reflexivity. Qed.

Lemma pow2_16 : 2 ^ 16 = 65536.
Proof. reflexivity. Qed.

Lemma mul256_256 : 256 * 256 = 65536.
Proof.
  rewrite <- pow2_8, <- pow2_16, <- Nat.pow_add_r.
  reflexivity.
Qed.

Lemma div256' : forall hi lo, lo < 256 -> (lo + 256 * hi) / 256 = hi.
Proof.
  intros hi lo Hlo. symmetry. apply Nat.div_unique with (r := lo); lia.
Qed.

Lemma mod256' : forall hi lo, lo < 256 -> (lo + 256 * hi) mod 256 = lo.
Proof.
  intros hi lo Hlo. symmetry. apply Nat.mod_unique with (q := hi) (r := lo); lia.
Qed.

Lemma word_bytes_roundtrip : forall w, w < 256 * 256 ->
  bytes_to_word (word_to_bytes w) = w.
Proof.
  intros w Hw. unfold bytes_to_word, word_to_bytes, byte_lo, byte_hi.
  assert (Hdiv : w / 256 < 256).
  { apply Nat.Div0.div_lt_upper_bound. exact Hw. }
  rewrite (Nat.mod_small _ _ Hdiv).
  pose proof (Nat.div_mod_eq w 256) as Hdm. lia.
Qed.

Lemma bytes_word_roundtrip : forall lo hi, lo < 256 -> hi < 256 ->
  word_to_bytes (bytes_to_word [lo; hi]) = [lo; hi].
Proof.
  intros lo hi Hlo Hhi. unfold bytes_to_word, word_to_bytes, byte_lo, byte_hi.
  rewrite (mod256' hi lo Hlo).
  rewrite (div256' hi lo Hlo).
  rewrite Nat.mod_small by exact Hhi.
  reflexivity.
Qed.
