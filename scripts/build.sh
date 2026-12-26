#!/usr/bin/env bash
# Compile les preuves (Rocq 9.2) dans build/, affiche les axiomes, refuse Admitted/Axiom.
set -euo pipefail
cd "$(dirname "$0")/.."
rm -rf build
mkdir -p build
cp spec/*.v proofs/*.v build/
python3 scripts/test-check.py
python3 scripts/check-rocq.py sources build/*.v || { echo "ERREUR : Admitted ou axiome dans les sources"; exit 1; }
cd build
for f in Hex Sha512 Hmac TestHmac Protocole Temoins Encodage Instance; do
  if ! rocq c -q -Q . Attest "$f.v" > "$f.log" 2>&1; then echo "ERREUR : $f.v"; tail -n 40 "$f.log"; exit 1; fi
done
cat ./*.log
total=$(cat ./*.v | grep -cE '^Print Assumptions ')
closed=$(cat ./*.log | grep -c '^Closed under the global context' || true)
echo "Closed under the global context : $closed / $total"
attendu=48 # à ajuster quand un théorème contrôlé est ajouté ou retiré
[ "$total" -eq "$attendu" ] && [ "$closed" -eq "$attendu" ] || { echo "ERREUR : $attendu théorèmes attendus"; exit 1; }
