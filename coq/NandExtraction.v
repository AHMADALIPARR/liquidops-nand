(* SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001 *)
(* NandExtraction: the Coq kernel, extracted to OCaml.
   The extraction below produces an OCaml rendering of the verified
   step/run/decode/encode functions, for cross-checking only.
   The extracted code is NOT the admitted runtime: the admitted
   native runtime is the freestanding C11 core in ../native/.
   The extraction exists so the Coq model can be executed and
   differentially tested against the C core and the Haskell model
   without re-proving anything, and so the extraction itself is
   checked (the generated file must compile under ocamlc). *)
Require Import Bool Lia Arith.
Require Import NandTransition.
Require Import NandTermination.
Require Import NandEncoding.
Require Import Extraction.

Extraction Language OCaml.
Extraction "nand_extracted.ml" step run decode encode.
