#!/bin/sh
# SPDX-License-Identifier: LicenseRef-Sovereign-Leviathan-SL-AGPL3-001
# Per-instruction Haskell-vs-C state comparison (PH11D item 4).
# Runs native/nand_stepdiff and the Haskell nand-stepdiff-run over the
# five golden binaries and all NAND# lowered binaries, and diffs the
# full per-step transcripts byte for byte. Usage: ./stepdiff.sh
set -e
cd "$(dirname "$0")"
ROOT="$(dirname "$PWD")"
HS_RUN="$HOME/.ghcup/bin/cabal run nand-stepdiff-run --"
pass=0
fail=0
for f in ../tests/golden/*.bin ../tests/nsharp/*.bin; do
    name="$(basename "$f")"
    f_abs="$PWD/$f"
    ./nand_stepdiff "$f_abs" > /tmp/stepdiff_c.txt
    (cd "$ROOT" && $HS_RUN "$f_abs" > /tmp/stepdiff_hs.txt 2>/tmp/stepdiff_hs.err)
    if cmp -s /tmp/stepdiff_c.txt /tmp/stepdiff_hs.txt; then
        echo "[ok  ] $name ($(wc -l < /tmp/stepdiff_c.txt | tr -d ' ') states identical)"
        pass=$((pass + 1))
    else
        echo "[FAIL] $name"
        diff /tmp/stepdiff_c.txt /tmp/stepdiff_hs.txt | head -10
        fail=$((fail + 1))
    fi
done
echo "step-diff: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
