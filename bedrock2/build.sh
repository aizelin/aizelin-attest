#!/usr/bin/env bash
# Compile HMAC-SHA-512, le rapport d'attestation, l'effacement des zones de travail, la mesure de l'image, l'attestation réunie (mesurer, signer, effacer), pour toute longueur de clé, et l'effacement de la pile et des registres (aussi pour toute longueur de clé) en bedrock2 (code, preuve, témoins) au-dessus du sha512 prouvé
# d'aizelin-secure-boot, puis les contre-épreuves (code faussé : la preuve doit échouer). Rocq 9.2.
# Usage : SB=<aizelin-secure-boot> B=<bedrock2 construit> bedrock2/build.sh
# SB : arbre d'aizelin-secure-boot contenant le contrat [spec_of_sha512_len] ; lu, jamais modifié.
# B  : racine d'un bedrock2 déjà construit (bedrock2, coqutil, riscv-coq et compilateur).
# DELAI_MUTANT : secondes par preuve d'un mutant (600) ; un dépassement est une erreur.
# W : dossier de travail ; ROCQ_BIN : dossier de [rocq] ; MEM_KO : plafond mémoire ; SANS_MUTANTS=1 : sans contre-épreuves.
set -euo pipefail
: "${SB:?dossier d'aizelin-secure-boot}" "${B:?racine d'un bedrock2 construit}"
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
W=${W:-$HOME/attest-bedrock}
MEM_KO=${MEM_KO:-4000000}
[ -z "${ROCQ_BIN:-}" ] || export PATH="$ROCQ_BIN:$PATH"
grep -q spec_of_sha512_len "$SB/proofs/Sha512Main.v" || { echo "ERREUR : SB sans spec_of_sha512_len"; exit 1; }
cmp -s <(tr -d '\r' < "$SB/spec/Sha512.v") <(tr -d '\r' < "$root/spec/Sha512.v") || { echo "ERREUR : spec/Sha512.v diffère"; exit 1; }

rm -rf "$W/sb" "$W/attest" "$W/hmac"
mkdir -p "$W/sb" "$W/attest" "$W/hmac"
cp "$SB"/spec/{Hex,Sha512,Dice,TestDice}.v "$SB"/proofs/{Sha512*,DiceMain}.v "$SB"/src/verify/{Sha512Code,DiceCode}.v "$W/sb/"
cp "$root"/spec/{Hex,Sha512}.v "$root"/proofs/{Hmac,TestHmac,Protocole,Encodage,Instance}.v "$W/attest/"
cp "$root"/bedrock2/*.v "$W/hmac/"

flags=(-w -deprecated-since-9.0 -Q "$B/deps/coqutil/src/coqutil" coqutil -Q "$B/deps/riscv-coq/src/riscv" riscv
  -Q "$B/bedrock2/src/bedrock2" bedrock2 -Q "$B/compiler/src/compiler" compiler)
compile() { # dossier module
  (cd "$W/$1" && case $1 in
     sb) q=(-Q . AizelinSB) ;;
     attest) q=(-Q . Attest) ;;
     hmac) q=(-Q ../sb AizelinSB -Q ../attest Attest -Q . AizelinHmac) ;;
   esac
   python3 "$SB/scripts/rocq-guard.py" "$MEM_KO" rocq compile "${flags[@]}" "${q[@]}" "$2.v" > "$2.log" 2>&1)
}
etape() { # dossier module...
  local d=$1 f; shift
  for f; do
    compile "$d" "$f" || { grep -v '^Warning' "$W/$d/$f.log" | grep -B3 -A40 Error | head -60; echo "ECHEC $f"; exit 1; }
    echo "ok $f"
  done
}
etape sb Sha512 Hex Dice TestDice Sha512Bits Sha512Spec Sha512Pad Sha512Code Sha512Mem Sha512Prims Sha512Block Sha512Steps \
  Sha512Sched Sha512Round Sha512Fold Sha512Loop Sha512Compress Sha512Tail Sha512Main DiceCode DiceMain
etape attest Hex Sha512 Hmac TestHmac Protocole Encodage Instance
etape hmac HmacCode HmacMain HmacClosed ReportCode ReportMain ReportClosed WipeCode WipeMain WipeClosed WipeSize WipeRiscv WipeRiscvWitness
etape hmac MeasureCode MeasureMain MeasureClosed
etape hmac FullCode FullMain FullClosed FullSize FullRiscv FullRiscvWitness
etape hmac CleanCode CleanRiscv CleanRiscvWitness
etape hmac AnyKeyCode AnyKeyMain AnyKeyClosed AnyKeySize AnyKeyRiscv AnyKeyRiscvWitness
etape hmac AnyCleanCode AnyCleanRiscv AnyCleanRiscvWitness

python3 "$root/scripts/check-rocq.py" sources "$W"/hmac/*.v "$W"/attest/*.v "$W"/sb/{Sha512*,Dice*}.v ||
  { echo "ERREUR : Admitted ou axiome dans les sources"; exit 1; }
logs=("$W"/hmac/{HmacMain,HmacClosed,ReportMain,ReportClosed,WipeMain,WipeClosed,WipeSize,MeasureMain,MeasureClosed,FullMain,FullClosed,FullSize,CleanCode,AnyKeyMain,AnyKeyClosed,AnyKeySize,AnyCleanCode}.log)
riscv=("$W"/hmac/{WipeRiscv,WipeRiscvWitness,FullRiscv,FullRiscvWitness,CleanRiscv,CleanRiscvWitness,AnyKeyRiscv,AnyKeyRiscvWitness,AnyCleanRiscv,AnyCleanRiscvWitness}.log)
for t in xpad_step_ok hmac_ok hmac_closed hmac_witness put_len8_ok copy_byte_ok copy_bytes_ok report_msg_ok report_ok \
  report_closed report_model report_run report_witness report_edges wipe_byte_ok wipe_ok attest_report_wiped_ok \
  attest_report_wiped_closed wiped_witness compile_wiped valid_wiped attest_report_wiped_riscv riscv_non_vide \
  short_stack_refused no_code_refused \
  measured_ok measured_closed measured_model measured_run measured_witness measured_edges \
  attest_measured_wiped_ok attest_measured_wiped_closed full_witness compile_full valid_full attest_measured_wiped_riscv \
  full_riscv_non_vide full_short_stack_refused full_no_code_refused \
  clean_pos_ok frame_bytes_ok attest_clean_riscv clean_riscv_non_vide clean_short_stack_refused clean_no_code_refused \
  attest_any_key_ok attest_any_key_closed any_key_witness compile_any valid_any attest_any_key_riscv \
  any_riscv_non_vide any_short_stack_refused any_no_code_refused \
  any_clean_pos_ok any_callee_pos_ok any_frame_bytes_ok attest_any_key_clean_riscv any_clean_riscv_non_vide any_clean_riscv_cadre_non_vide \
  any_clean_short_stack_refused any_clean_no_code_refused; do
  grep -qxF "Print Assumptions $t." "$W"/hmac/*.v || { echo "ERREUR : axiomes de $t non affichés"; exit 1; }
done
total=$(cat "$W"/hmac/*.v | grep -cE '^Print Assumptions ')
closed=$(cat "${logs[@]}" "${riscv[@]}" | grep -c '^Closed under the global context' || true)
# Seuls les théorèmes sur le code machine et leurs témoins dépendent d'axiomes, et exactement de ces deux
# (hérités de riscv-coq).
attendus="FunctionalExtensionality.functional_extensionality_dep PropExtensionality.propositional_extensionality "
axiomes_de() { sed -n '/^Axioms:/,/^Closed/p' "$1" | grep -oE "^[A-Za-z_][A-Za-z0-9_.']*" | grep -vxE 'Axioms|Closed|(full_|clean_|any_|any_clean_)?riscv_non_vide|any_clean_riscv_cadre_non_vide|attest_clean_riscv|attest_any_key_clean_riscv' | sort -u | tr '\n' ' '; }
for f in "${riscv[@]}"; do
  [ "$(axiomes_de "$f")" = "$attendus" ] || { cat "$f"; echo "ERREUR : axiomes de $f ($(axiomes_de "$f"))"; exit 1; }
done
if [ "$closed" != "$((total - 11))" ] || grep -q '^Axioms' "${logs[@]}"; then
  cat "${logs[@]}" "${riscv[@]}"; echo "ERREUR : axiomes ($closed/$total)"; exit 1
fi
echo "Closed under the global context : $closed / $total"
echo "théorèmes sur le code machine, axiomes : $attendus"
for f in WipeSize FullSize AnyKeySize; do echo "$f : $(grep -A1 -m1 '^ *= (' "$W/hmac/$f.log" | head -1)"; done

# Contre-épreuves : chaque code faussé doit compiler et faire échouer la preuve.
mutant() { # code preuve nom expression-sed
  local code=$1 preuve=$2 nom=$3
  sed "$4" "$root/bedrock2/$code.v" > "$W/hmac/$code.v"
  if cmp -s "$W/hmac/$code.v" "$root/bedrock2/$code.v"; then echo "MUTANT $nom : motif introuvable"; exit 1; fi
  compile hmac "$code" || { echo "MUTANT $nom : $code ne compile plus"; exit 1; }
  # Un arrêt par la garde (délai ou mémoire) n'est pas un refus de la preuve.
  if GARDE_DELAI=${DELAI_MUTANT:-600} compile hmac "$preuve"; then echo "MUTANT $nom ACCEPTE"; exit 1; fi
  if grep -q '^GARDE : .*SIGKILL' "$W/hmac/$preuve.log"; then
    echo "ERREUR : mutant $nom arrêté par la garde"; grep '^GARDE' "$W/hmac/$preuve.log"; exit 1
  fi
  if grep -qE 'Cannot find a physical path|Unable to locate|makes inconsistent assumptions' "$W/hmac/$preuve.log"; then
    echo "MUTANT $nom : dépendance absente ou périmée"; exit 1
  fi
  where=$(grep -m1 -B1 '^Error' "$W/hmac/$preuve.log" | grep "^File \"\./$preuve.v\"") ||
    { echo "MUTANT $nom : échec hors de la preuve"; cat "$W/hmac/$preuve.log"; exit 1; }
  echo "ok mutant $nom refusé : $where"
  cp "$root/bedrock2/$code.v" "$W/hmac/$code.v"
  compile hmac "$code"
}
if [ "${SANS_MUTANTS:-0}" != 1 ]; then
  mutant HmacCode HmacMain bourrages-inverses 's/\$0x36)/$0xTMP)/; s/\$0x5c)/$0x36)/; s/\$0xTMP)/$0x5c)/'
  mutant HmacCode HmacMain longueur-interne 's/len + \$128, ob/len, ob/'
  mutant HmacCode HmacMain cle-non-completee 's/b = \$0 };/b = $1 };/'
  mutant ReportCode ReportMain nonce-empreinte-echanges \
    's/copy_bytes(p, n, nlen)/copy_bytes(p, TMP, nlen)/; s/copy_bytes(p, h, \$64)/copy_bytes(p, n, $64)/; s/TMP/h/'
  mutant ReportCode ReportMain longueur-sortie-omise 's/put_len8(p + \$64, olen);//'
  mutant ReportCode ReportMain longueur-sortie-fausse 's/put_len8(p + \$64, olen)/put_len8(p + $64, nlen)/'
  mutant ReportCode ReportMain longueur-totale 's/+ \$96;/+ $95;/'
  mutant ReportCode ReportMain decalage-descripteur 's/load4(d + \$24)/load4(d + $20)/'
  mutant WipeCode WipeMain effacement-trop-court 's/len + \$128)/len + $127)/'
  mutant WipeCode WipeMain ws-oublie 's/wipe(ws, \$1024)/wipe(ws, $0)/'
  mutant WipeCode WipeMain ob-oublie 's/wipe(ob, \$192)/wipe(ob, $0)/'
  mutant MeasureCode MeasureMain image-longueur-fausse 's/load4(d + \$40)/load4(d + $40) - $1/'
  mutant MeasureCode MeasureMain empreinte-non-recalculee 's/sha512(load4.*);$/store1(ws, $0);/'
  mutant MeasureCode MeasureMain image-adresse-fausse 's/load4(d + \$36)/load4(d + $24)/'
  mutant FullCode FullMain reunion-ws-non-efface 's/wipe(ws, \$1024)/wipe(ws, $0)/'
  mutant FullCode FullMain reunion-ob-non-efface 's/wipe(ob, \$192)/wipe(ob, $0)/'
  mutant FullCode FullMain reunion-buf-trop-court 's/len + \$128)/len + $127)/'
  mutant FullCode FullMain reunion-appel-omis 's/unpack! len = attest_measured(.*);$/len = $0;/'
  mutant CleanCode CleanRiscv registre-non-efface 's/16; 17; 28/16; 28/'
  mutant CleanCode CleanRiscv mot-de-pile-non-efface 's/(seq 1 150)/(seq 1 149)/'
  mutant CleanCode CleanRiscv effacement-de-pile-omis 's/(seq 1 150)/(seq 1 0)/'
  mutant AnyCleanCode AnyCleanRiscv cle-longue-registre-non-efface 's/++ wrap_regs ++/++ (IInstruction (Addi 0 0 0) :: List.tl wrap_regs) ++/'
  mutant AnyCleanCode AnyCleanRiscv cle-longue-mot-de-pile-non-efface 's/(seq 1 171)/(seq 1 170)/'
  mutant AnyCleanCode AnyCleanRiscv cle-longue-effacement-de-pile-omis 's/(seq 1 171)/(seq 1 0)/'
  mutant AnyKeyCode AnyKeyMain cle-seuil-trop-grand 's/(\$128 < klen)/($200 < klen)/'
  mutant AnyKeyCode AnyKeyMain cle-seuil-129 's/(\$128 < klen)/($129 < klen)/'
  mutant AnyKeyCode AnyKeyMain cle-seuil-127 's/(\$128 < klen)/($127 < klen)/'
  mutant AnyKeyCode AnyKeyMain cle-longueur-non-remplacee 's/store4(d + \$4, \$64)/store4(d + $4, klen)/'
  mutant AnyKeyCode AnyKeyMain cle-empreinte-non-effacee 's/wipe(hk, \$64)/wipe(hk, $0)/'
  mutant AnyKeyCode AnyKeyMain cle-descripteur-non-retabli 's/store4(d, key);//'
  mutant AnyKeyCode AnyKeyMain cle-longueur-non-retablie 's/store4(d + \$4, klen);//'
  echo PASS
else
  echo "PASS (sans contre-épreuves)"
fi
