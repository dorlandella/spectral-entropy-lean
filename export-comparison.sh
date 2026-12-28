#!/usr/bin/env bash
# Locally build trusted input, export exactly the comparator target and primitive list
# used by Lake 4.36, then use the normal comparator sandbox for its check.
set -euo pipefail
cd "$(dirname "$0")"
out="${1:?supply a directory with room for the NDJSON exports}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
lake build Solution Challenge
names=(Recurrence.two_sided Recurrence.zero_regime Recurrence.second_order_bits
  propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight
  String.ofList Char.ofNat List eagerReduce Nat String String.mk Char
  optParam autoParam semiOutParam outParam)
lake env leanexport Challenge -- "${names[@]}" > "$out/challenge.ndjson"
lake env leanexport Solution -- "${names[@]}" > "$out/solution.ndjson"
lake comparator --config comparator.json --challenge-from-export "$out/challenge.ndjson" --solution-from-export "$out/solution.ndjson"
