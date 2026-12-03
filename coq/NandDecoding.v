(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandDecoding: decoding is the exact inverse of encoding, on
   canonical instructions and canonical words.
   Two facts, kept separate as the migration spec requires:
   - opcode validity (the op field names a defined instruction) and
     canonical validation (every field in range) are different checks;
   - the round-trip [encode (decode w) = w] holds for canonical words
     only. A HALT word with junk in its unused fields decodes to IHalt
     (the decoder ignores those fields, exactly as the supplied ISA
     decoder does), but re-encoding IHalt produces the canonical word
     with those fields zero. That is the spec's own qualification:
     round-trip holds "for defined encodings". *)
Require Import Bool Lia Arith.
Require Import NandInstruction.
Require Import NandEncoding.

(* The four fields of a word built from an opcode and three fields. *)
Lemma fields_of_encode : forall k d a b,
  k < 16 -> d < 16 -> a < 16 -> b < 16 ->
  field_op (k * 4096 + d * 256 + a * 16 + b) = k
  /\ field_dst (k * 4096 + d * 256 + a * 16 + b) = d
  /\ field_a (k * 4096 + d * 256 + a * 16 + b) = a
  /\ field_b (k * 4096 + d * 256 + a * 16 + b) = b.
Proof.
  intros k d a b Hk Hd Ha Hb.
  repeat split.
  - unfold field_op.
    replace (k * 4096 + d * 256 + a * 16 + b)
      with (k * 4096 + (d * 256 + a * 16 + b)) by lia.
    rewrite div4096 by lia. reflexivity.
  - unfold field_dst.
    replace (k * 4096 + d * 256 + a * 16 + b)
      with ((k * 16 + d) * 256 + (a * 16 + b)) by lia.
    rewrite div256 by lia. rewrite mod16 by lia. reflexivity.
  - unfold field_a.
    replace (k * 4096 + d * 256 + a * 16 + b)
      with ((k * 256 + d * 16 + a) * 16 + b) by lia.
    rewrite div16 by lia.
    replace (k * 256 + d * 16 + a) with ((k * 16 + d) * 16 + a) by lia.
    rewrite mod16 by lia. reflexivity.
  - unfold field_b.
    replace (k * 4096 + d * 256 + a * 16 + b)
      with ((k * 256 + d * 16 + a) * 16 + b) by lia.
    rewrite mod16 by lia. reflexivity.
Qed.

(* Decoding inverts encoding on canonical instructions. *)
(* Note: the field facts are supplied with [pose proof] and explicit
   premises. [destruct] on the partially applied lemma is pathologically
   slow (25s for the ILdi case alone) because it generalises the goal
   over the div/mod instance; [pose proof] of the fully applied term
   is fast. *)
Lemma decode_encode : forall i, is_canonical i -> decode (encode i) = i.
Proof.
  intros i H.
  destruct i as [d a b | | d a im | d a im | d im | a | d a | op d a b];
    simpl in H; cbn [encode]; unfold decode.
  - (* INand *)
    replace (d * 256 + a * 16 + b) with (0 * 4096 + d * 256 + a * 16 + b) by lia.
    pose proof (fields_of_encode 0 d a b
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as [Hop [Hdst [Ha Hb]]].
    rewrite Hop, Hdst, Ha, Hb. reflexivity.
  - (* IHalt *)
    replace (1 * 4096) with (1 * 4096 + 0 * 256 + 0 * 16 + 0) by lia.
    pose proof (fields_of_encode 1 0 0 0
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as [Hop [Hdst [Ha Hb]]].
    rewrite Hop. reflexivity.
  - (* ILoad *)
    pose proof (fields_of_encode 2 d a im
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as [Hop [Hdst [Ha Hb]]].
    rewrite Hop, Hdst, Ha, Hb. reflexivity.
  - (* IStore *)
    pose proof (fields_of_encode 3 d a im
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as [Hop [Hdst [Ha Hb]]].
    rewrite Hop, Hdst, Ha, Hb. reflexivity.
  - (* ILdi *)
    assert (Him16 : im / 16 < 16).
    { apply Nat.div_lt_upper_bound.
      - discriminate.
      - replace (16 * 16) with 256 by reflexivity. lia. }
    assert (Himmod : im mod 16 < 16).
    { apply Nat.mod_upper_bound. discriminate. }
    pose proof (fields_of_encode 4 d (im / 16) (im mod 16)
                  ltac:(lia) ltac:(lia) Him16 Himmod) as [Hop [Hdst [Ha Hb]]].
    rewrite Hop, Hdst, Ha, Hb.
    f_equal. rewrite Nat.mul_comm. symmetry. apply Nat.div_mod_eq.
  - (* IJmp *)
    replace (5 * 4096 + a * 16) with (5 * 4096 + 0 * 256 + a * 16 + 0) by lia.
    pose proof (fields_of_encode 5 0 a 0
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as [Hop [Hdst [Ha Hb]]].
    rewrite Hop, Ha. reflexivity.
  - (* IJz *)
    replace (6 * 4096 + d * 256 + a * 16) with (6 * 4096 + d * 256 + a * 16 + 0) by lia.
    pose proof (fields_of_encode 6 d a 0
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as [Hop [Hdst [Ha Hb]]].
    rewrite Hop, Hdst, Ha. reflexivity.
  - (* IInvalid *)
    destruct H as [Hop [Hop16 [Hd [Ha Hb]]]].
    pose proof (fields_of_encode op d a b
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as [Hop' [Hdst [Ha' Hb']]].
    rewrite Hop', Hdst, Ha', Hb'.
    destruct op as [|[|[|[|[|[|[|op']]]]]]];
      [exfalso; lia | exfalso; lia | exfalso; lia | exfalso; lia |
       exfalso; lia | exfalso; lia | exfalso; lia | reflexivity].
Qed.

(* Every decoded word is a canonical instruction. *)
Lemma decode_canonical : forall w, w < 65536 -> is_canonical (decode w).
Proof.
  intros w Hw.
  destruct (word_fields w Hw) as [_ [Hop [Hdst [Ha Hb]]]].
  unfold decode.
  destruct (field_op w) as [|[|[|[|[|[|[|op]]]]]]] eqn:Eop;
    cbn [is_canonical].
  - repeat split; lia.
  - exact I.
  - repeat split; lia.
  - repeat split; lia.
  - repeat split; lia.
  - repeat split; lia.
  - repeat split; lia.
  - repeat split; lia.
Qed.

(* A word is canonical when its unused fields are zero. *)
Definition word_canonical (w : nat) : Prop :=
  match field_op w with
  | 0 => True
  | 1 => field_dst w = 0 /\ field_a w = 0 /\ field_b w = 0
  | 2 => True
  | 3 => True
  | 4 => True
  | 5 => field_dst w = 0 /\ field_b w = 0
  | 6 => field_b w = 0
  | _ => True
  end.

(* Encoding inverts decoding on canonical words.
   Note: the word decomposition Hwf is used as a hypothesis by lia,
   never rewritten into the goal — rewriting it would duplicate the
   decomposition inside every field application. *)
Lemma encode_decode : forall w,
  w < 65536 -> word_canonical w -> encode (decode w) = w.
Proof.
  intros w Hw Hcan.
  destruct (word_fields w Hw) as [Hwf [Hop [Hdst [Ha Hb]]]].
  unfold decode.
  destruct (field_op w) as [|[|[|[|[|[|[|op]]]]]]] eqn:Eop;
    cbn [encode].
  - lia.
  - unfold word_canonical in Hcan. rewrite Eop in Hcan. simpl in Hcan.
    destruct Hcan as [Hd0 [Ha0 Hb0]]. lia.
  - lia.
  - lia.
  (* ILdi: re-encoding splits the immediate back into nibbles via /16
     and mod 16; collapse them with div16/mod16 before lia, which
     cannot see through div/mod. *)
  - rewrite div16 by lia. rewrite mod16 by lia. lia.
  - unfold word_canonical in Hcan. rewrite Eop in Hcan. simpl in Hcan.
    destruct Hcan as [Hd0 Hb0]. lia.
  - unfold word_canonical in Hcan. rewrite Eop in Hcan. simpl in Hcan.
    lia.
  - lia.
Qed.

(* Decoding is idempotent through encoding: decode is a retraction. *)
Lemma decode_encode_decode : forall w,
  w < 65536 -> decode (encode (decode w)) = decode w.
Proof.
  intros w Hw.
  apply decode_encode. apply decode_canonical. exact Hw.
Qed.

(* Opcode validity and canonical validation, separated. *)
Lemma decode_opcode_valid : forall w,
  w < 65536 -> field_op w < 7 -> opcode_of (decode w) < 7.
Proof.
  intros w Hw Hop. unfold decode.
  destruct (field_op w) as [|[|[|[|[|[|[|op]]]]]]] eqn:Eop;
    cbn [opcode_of]; lia.
Qed.

Lemma decode_opcode_invalid : forall w,
  w < 65536 -> 7 <= field_op w ->
  exists op, decode w = IInvalid op (field_dst w) (field_a w) (field_b w)
  /\ 7 <= op /\ op < 16.
Proof.
  intros w Hw Hop. unfold decode.
  destruct (field_op w) as [|[|[|[|[|[|[|op]]]]]]] eqn:Eop;
    [exfalso; lia | exfalso; lia | exfalso; lia | exfalso; lia |
     exfalso; lia | exfalso; lia | exfalso; lia | ].
  destruct (word_fields w Hw) as [_ [Hop' _]].
  exists (7 + op). split; [| split].
  - reflexivity.
  - lia.
  - lia.
Qed.
