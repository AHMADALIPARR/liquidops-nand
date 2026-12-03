(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandEncoding: the canonical 16-bit binary format.
   Word layout: OP[15:12] DST[11:8] A[7:4] B[3:0]. LDI carries its
   8-bit immediate split across A (high nibble) and B (low nibble).
   Programs are contiguous little-endian words at address 0, no header.
   Raw-word decoding (field extraction) is separate from semantic
   decoding (the [decode] function below), as the migration spec
   requires.
   Arithmetic note: [lia] cannot evaluate the large nat literal
   65536 (and 8192 and above) -- they are [Nat.of_num_uint]
   applications, opaque to [lia]. All bounds against 65536 therefore
   go through powers of two ([q4], [q8], [q16], [q5]) and the
   [Nat.div_unique] / [Nat.mod_unique] lemmas. [ring] is also
   unusable here: on nat it normalises coefficients in unary, so
   [ring] on a 4096 coefficient hangs (0.009s at 16, ~1s at 256,
   >60s at 4096); every equational side goal below is closed by
   [lia] instead, which handles constant coefficients directly. *)
Require Import Bool Lia Arith.
Require Import NandInstruction.

(* Powers of two used as the 16-bit bounds. *)
Lemma q4 : (4096 : nat) = 2 ^ 12.
Proof. reflexivity. Qed.

Lemma q8 : (256 : nat) = 2 ^ 8.
Proof. reflexivity. Qed.

Lemma q16 : (16 : nat) = 2 ^ 4.
Proof. reflexivity. Qed.

Lemma q5 : (65536 : nat) = 2 ^ 16.
Proof. reflexivity. Qed.

Lemma mul4096_16 : 4096 * 16 = 65536.
Proof. rewrite q4, q16, q5. rewrite <- Nat.pow_add_r. reflexivity. Qed.

Lemma pow_double : forall k, 2 ^ k + 2 ^ k = 2 ^ (S k).
Proof.
  intros k.
  replace (2 ^ k + 2 ^ k) with (2 * 2 ^ k) by lia.
  replace (2 * 2 ^ k) with (2 ^ 1 * 2 ^ k) by reflexivity.
  rewrite <- Nat.pow_add_r. reflexivity.
Qed.

Lemma pow_pos : forall k, 0 < 2 ^ k.
Proof. intros k. apply Nat.neq_0_lt_0. apply Nat.pow_nonzero. lia. Qed.

Lemma pow_lt_mono : forall a b, a < b -> 2 ^ a < 2 ^ b.
Proof. intros a b H. apply Nat.pow_lt_mono_r; lia. Qed.

(* Field extraction by division and remainder. *)
Definition field_op (w : nat) : nat := w / 4096.
Definition field_dst (w : nat) : nat := (w / 256) mod 16.
Definition field_a (w : nat) : nat := (w / 16) mod 16.
Definition field_b (w : nat) : nat := w mod 16.

(* Canonical binary encoding. *)
Definition encode (i : Instr) : nat :=
  match i with
  | INand d a b => d * 256 + a * 16 + b
  | IHalt => 1 * 4096
  | ILoad d a im => 2 * 4096 + d * 256 + a * 16 + im
  | IStore d a im => 3 * 4096 + d * 256 + a * 16 + im
  | ILdi d im => 4 * 4096 + d * 256 + (im / 16) * 16 + (im mod 16)
  | IJmp a => 5 * 4096 + a * 16
  | IJz d a => 6 * 4096 + d * 256 + a * 16
  | IInvalid op d a b => op * 4096 + d * 256 + a * 16 + b
  end.

(* Semantic decoding: the op field selects the constructor. *)
Definition decode (w : nat) : Instr :=
  match field_op w with
  | 0 => INand (field_dst w) (field_a w) (field_b w)
  | 1 => IHalt
  | 2 => ILoad (field_dst w) (field_a w) (field_b w)
  | 3 => IStore (field_dst w) (field_a w) (field_b w)
  | 4 => ILdi (field_dst w) (field_a w * 16 + field_b w)
  | 5 => IJmp (field_a w)
  | 6 => IJz (field_dst w) (field_a w)
  | op => IInvalid op (field_dst w) (field_a w) (field_b w)
  end.

(* Division and remainder helpers. [Nat.div_unique] and [Nat.mod_unique]
   conclude with the quotient/remainder on the left, hence [symmetry]. *)
Lemma div256 : forall x r, r < 256 -> (x * 256 + r) / 256 = x.
Proof.
  intros x r Hr. symmetry. apply Nat.div_unique with (r := r).
  - exact Hr.
  - lia.
Qed.

Lemma div16 : forall x r, r < 16 -> (x * 16 + r) / 16 = x.
Proof.
  intros x r Hr. symmetry. apply Nat.div_unique with (r := r).
  - exact Hr.
  - lia.
Qed.

Lemma div4096 : forall x r, r < 4096 -> (x * 4096 + r) / 4096 = x.
Proof.
  intros x r Hr. symmetry. apply Nat.div_unique with (r := r).
  - exact Hr.
  - lia.
Qed.

Lemma mod16 : forall x r, r < 16 -> (x * 16 + r) mod 16 = r.
Proof.
  intros x r Hr. symmetry. apply Nat.mod_unique with (q := x) (r := r).
  - exact Hr.
  - lia.
Qed.

Lemma mod256 : forall x r, r < 256 -> (x * 256 + r) mod 256 = r.
Proof.
  intros x r Hr. symmetry. apply Nat.mod_unique with (q := x) (r := r).
  - exact Hr.
  - lia.
Qed.

(* Term bounds: a field times its place value stays below a power of two. *)
Lemma term256 : forall d, d < 16 -> d * 256 < 2 ^ 12.
Proof. intros d Hd. rewrite <- q4. lia. Qed.

Lemma term16 : forall a, a < 16 -> a * 16 < 2 ^ 8.
Proof. intros a Ha. rewrite <- q8. lia. Qed.

Lemma term1 : forall b, b < 16 -> b < 2 ^ 4.
Proof. intros b Hb. rewrite <- q16. exact Hb. Qed.

(* An opcode multiple of 4096 stays below 2^15 (the largest is 6*4096). *)
Lemma opcode_lt : forall k, k <= 6 -> k * 4096 < 2 ^ 15.
Proof.
  intros k Hk.
  apply Nat.le_lt_trans with (m := 6 * 4096).
  - apply Nat.mul_le_mono_r. exact Hk.
  - assert (H6 : 6 * 4096 = 2 ^ 14 + 2 ^ 13) by reflexivity.
    rewrite H6.
    apply Nat.lt_le_trans with (m := 2 ^ 14 + 2 ^ 14).
    + apply Nat.add_lt_mono_l. apply pow_lt_mono. lia.
    + rewrite pow_double. apply Nat.le_refl.
Qed.

(* A sum of four bounded terms stays below 2^16. *)
Lemma sum4_lt_pow16 : forall a b c d,
  a < 2 ^ 15 -> b < 2 ^ 12 -> c < 2 ^ 8 -> d < 2 ^ 4 ->
  a + b + c + d < 2 ^ 16.
Proof.
  intros a b c d Ha Hb Hc Hd.
  assert (Hdbl15 : 2 ^ 15 + 2 ^ 15 = 2 ^ 16) by (apply pow_double).
  assert (Hb13 : b < 2 ^ 13).
  { apply Nat.lt_trans with (m := 2 ^ 12); [exact Hb | apply pow_lt_mono; lia]. }
  assert (Hc13 : c < 2 ^ 13).
  { apply Nat.lt_trans with (m := 2 ^ 8); [exact Hc | apply pow_lt_mono; lia]. }
  assert (Hd13 : d < 2 ^ 13).
  { apply Nat.lt_trans with (m := 2 ^ 4); [exact Hd | apply pow_lt_mono; lia]. }
  assert (Hbcd : b + c + d < 3 * 2 ^ 13).
  { assert (b + c + d < 2 ^ 13 + 2 ^ 13 + 2 ^ 13).
    { apply Nat.add_lt_mono; [apply Nat.add_lt_mono; assumption | assumption]. }
    lia. }
  assert (H3 : 3 * 2 ^ 13 < 2 ^ 15).
  { assert (H4 : 4 * 2 ^ 13 = 2 ^ 15).
    { replace 4 with (2 ^ 2) by reflexivity. rewrite <- Nat.pow_add_r. reflexivity. }
    apply Nat.lt_le_trans with (m := 4 * 2 ^ 13).
    - apply Nat.mul_lt_mono_pos_r; [apply pow_pos | lia].
    - rewrite H4. apply Nat.le_refl. }
  assert (Hbcd15 : b + c + d < 2 ^ 15).
  { apply Nat.lt_trans with (m := 3 * 2 ^ 13); assumption. }
  replace (a + b + c + d) with (a + (b + c + d)) by lia.
  apply Nat.lt_le_trans with (m := 2 ^ 15 + 2 ^ 15).
  - apply Nat.add_lt_mono; assumption.
  - rewrite Hdbl15. apply Nat.le_refl.
Qed.

(* A canonical instruction encodes to a 16-bit word. *)
Lemma encode_lt : forall i, is_canonical i -> encode i < 65536.
Proof.
  intros i H.
  destruct i as [d a b | | d a im | d a im | d im | a | d a | op d a b];
    simpl in H; cbn [encode]; rewrite q5.
  - (* INand *)
    apply (sum4_lt_pow16 0 (d * 256) (a * 16) b).
    + apply pow_pos.
    + apply term256; lia.
    + apply term16; lia.
    + apply term1; lia.
  - (* IHalt *)
    apply (sum4_lt_pow16 (1 * 4096) 0 0 0).
    + apply opcode_lt. lia.
    + apply pow_pos.
    + apply pow_pos.
    + apply pow_pos.
  - (* ILoad *)
    apply (sum4_lt_pow16 (2 * 4096) (d * 256) (a * 16) im).
    + apply opcode_lt. lia.
    + apply term256; lia.
    + apply term16; lia.
    + apply term1; lia.
  - (* IStore *)
    apply (sum4_lt_pow16 (3 * 4096) (d * 256) (a * 16) im).
    + apply opcode_lt. lia.
    + apply term256; lia.
    + apply term16; lia.
    + apply term1; lia.
  - (* ILdi *)
    apply (sum4_lt_pow16 (4 * 4096) (d * 256) ((im / 16) * 16) (im mod 16)).
    + apply opcode_lt. lia.
    + apply term256; lia.
    + assert (Hc : (im / 16) * 16 < 2 ^ 8).
      { assert (Hdiv : im / 16 < 16).
        { apply Nat.div_lt_upper_bound.
          - discriminate.
          - replace (16 * 16) with 256 by reflexivity. lia. }
        assert (H16 : 16 * 16 = 2 ^ 8) by (rewrite <- q8; reflexivity).
        apply Nat.lt_le_trans with (m := 16 * 16).
        - apply Nat.mul_lt_mono_pos_r; lia.
        - rewrite H16. apply Nat.le_refl. }
      exact Hc.
    + assert (Hd : im mod 16 < 2 ^ 4).
      { rewrite <- q16. apply Nat.mod_upper_bound. discriminate. }
      exact Hd.
  - (* IJmp *)
    replace (5 * 4096 + a * 16) with (5 * 4096 + 0 + a * 16 + 0) by lia.
    apply (sum4_lt_pow16 (5 * 4096) 0 (a * 16) 0).
    + apply opcode_lt. lia.
    + apply pow_pos.
    + apply term16; lia.
    + apply pow_pos.
  - (* IJz *)
    replace (6 * 4096 + d * 256 + a * 16)
      with (6 * 4096 + d * 256 + a * 16 + 0) by lia.
    apply (sum4_lt_pow16 (6 * 4096) (d * 256) (a * 16) 0).
    + apply opcode_lt. lia.
    + apply term256; lia.
    + apply term16; lia.
    + apply pow_pos.
  - (* IInvalid *)
    destruct H as [Hop [Hop16 [Hd [Ha Hb]]]].
    apply Nat.lt_le_trans with (m := 61440 + 4096).
    + replace (op * 4096 + d * 256 + a * 16 + b)
        with (op * 4096 + (d * 256 + a * 16 + b)) by lia.
      apply Nat.add_le_lt_mono.
      * assert (Hop4096 : op * 4096 <= 61440).
        { assert (H61440 : 61440 = 15 * 4096) by reflexivity.
          rewrite H61440. apply Nat.mul_le_mono_r. lia. }
        exact Hop4096.
      * lia.
    + assert (Hsum : 61440 + 4096 = 2 ^ 16).
      { rewrite <- q5.
        assert (H61440 : 61440 = 15 * 4096) by reflexivity.
        rewrite H61440.
        replace (15 * 4096 + 4096) with (16 * 4096) by lia.
        reflexivity. }
      rewrite Hsum. apply Nat.le_refl.
Qed.

(* Every word splits back into its four fields. *)
Lemma word_fields : forall w, w < 65536 ->
  w = field_op w * 4096 + field_dst w * 256 + field_a w * 16 + field_b w
  /\ field_op w < 16 /\ field_dst w < 16 /\ field_a w < 16 /\ field_b w < 16.
Proof.
  intros w Hw.
  unfold field_op, field_dst, field_a, field_b.
  remember (w / 4096) as q0 eqn:Hq0.
  remember (w mod 4096) as r0 eqn:Hr0.
  remember (r0 / 256) as q1 eqn:Hq1.
  remember (r0 mod 256) as r1 eqn:Hr1.
  remember (r1 / 16) as q2 eqn:Hq2.
  remember (r1 mod 16) as r2 eqn:Hr2.
  assert (Hw0 : w = 4096 * q0 + r0).
  { rewrite Hq0, Hr0. exact (Nat.div_mod_eq w 4096). }
  assert (Hr0e : r0 = 256 * q1 + r1).
  { rewrite Hq1, Hr1. exact (Nat.div_mod_eq r0 256). }
  assert (Hr1e : r1 = 16 * q2 + r2).
  { rewrite Hq2, Hr2. exact (Nat.div_mod_eq r1 16). }
  assert (Hr0b : r0 < 4096) by (rewrite Hr0; apply Nat.mod_upper_bound; discriminate).
  assert (Hr1b : r1 < 256) by (rewrite Hr1; apply Nat.mod_upper_bound; discriminate).
  assert (Hr2b : r2 < 16) by (rewrite Hr2; apply Nat.mod_upper_bound; discriminate).
  assert (Hq0b : q0 < 16).
  { rewrite Hq0. apply Nat.div_lt_upper_bound.
    - discriminate.
    - rewrite mul4096_16. exact Hw. }
  assert (Hq1b : q1 < 16).
  { rewrite Hq1. apply Nat.div_lt_upper_bound.
    - discriminate.
    - replace (256 * 16) with 4096 by reflexivity. exact Hr0b. }
  assert (Hq2b : q2 < 16).
  { rewrite Hq2. apply Nat.div_lt_upper_bound.
    - discriminate.
    - replace (16 * 16) with 256 by reflexivity. exact Hr1b. }
  assert (Hw256 : w / 256 = 16 * q0 + q1).
  { symmetry. apply Nat.div_unique with (r := r1).
    - exact Hr1b.
    - rewrite Hw0, Hr0e. lia. }
  assert (Hw16 : w / 16 = 256 * q0 + 16 * q1 + q2).
  { symmetry. apply Nat.div_unique with (r := r2).
    - exact Hr2b.
    - rewrite Hw0, Hr0e, Hr1e. lia. }
  assert (Hfop : w / 4096 = q0) by (rewrite Hq0; reflexivity).
  assert (Hfdst : (w / 256) mod 16 = q1).
  { rewrite Hw256. symmetry. apply Nat.mod_unique with (q := q0) (r := q1).
    - exact Hq1b.
    - lia. }
  assert (Hfa : (w / 16) mod 16 = q2).
  { rewrite Hw16. symmetry. apply Nat.mod_unique with (q := 16 * q0 + q1) (r := q2).
    - exact Hq2b.
    - lia. }
  assert (Hfb : w mod 16 = r2).
  { symmetry. apply Nat.mod_unique with (q := 256 * q0 + 16 * q1 + q2) (r := r2).
    - exact Hr2b.
    - rewrite Hw0, Hr0e, Hr1e. lia. }
  repeat split.
  - rewrite Hfdst, Hfa, Hfb. rewrite Hw0, Hr0e, Hr1e. lia.
  - exact Hq0b.
  - rewrite Hfdst. exact Hq1b.
  - rewrite Hfa. exact Hq2b.
  - rewrite Hfb. exact Hr2b.
Qed.
