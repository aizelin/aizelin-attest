#!/usr/bin/env bash
# Compile les preuves (Rocq 9.2) dans build/, affiche les axiomes, refuse Admitted/Axiom.
set -euo pipefail
cd "$(dirname "$0")/.."
rm -rf build
mkdir -p build
cp proofs/*.v build/
cd build
for f in Protocole Temoins; do
  if ! rocq c -q -Q . Attest "$f.v" > "$f.log" 2>&1; then tail -n 40 "$f.log"; exit 1; fi
done
if grep -nE '\b(Admitted|admit|Axiom|Axioms|Parameter|Parameters|Conjecture)\b' ./*.v | grep -vE 'Aucun \[Axiom\]'; then
  echo "ERREUR : Admitted ou axiome dans les sources"; exit 1
fi
cat Temoins.log
total=$(grep -cE '^Print Assumptions ' Temoins.v)
closed=$(grep -c '^Closed under the global context' Temoins.log)
echo "Closed under the global context : $closed / $total"
[ "$total" -eq "$closed" ]
