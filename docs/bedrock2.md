# Code du rapport : bedrock2 et RV32IM

[English](bedrock2.en.md) · [README](../README.fr.md)

Le code de `bedrock2/` calcule l'empreinte d'une image et le tag d'un rapport, puis efface ses zones de travail. Ses preuves portent sur la sémantique source de bedrock2 et sur la machine RV32IM de riscv-coq, pas sur un vrai processeur. [Tableau récapitulatif](../README.fr.md#code-du-rapport-en-bedrock2-et-rv32im).

## HMAC-SHA-512 en bedrock2

`hmac_sha512(key, klen, buf, len, ob, out, kp, ws)` ([`HmacCode.v`](../bedrock2/HmacCode.v)) appelle deux fois le `sha512` en bedrock2 d'aizelin-secure-boot, déjà prouvé. `buf` : 128 octets libres puis le message ; `ob` : 192 octets de travail ; `kp` : constantes K (640 octets, lues) ; `ws` : 1024 octets de travail ; `out` : 64 octets.

| Théorème | Énoncé |
|---|---|
| `hmac_ok` | si `klen ≤ 128`, `128 + len < 2^32`, `kp` contient K, les longueurs ci-dessus sont respectées et les zones sont deux à deux disjointes : l'appel termine, `out` contient `hmac_sha512 clé message` (`proofs/Hmac.v`), clé, message et K sont inchangés, la mémoire hors des zones citées aussi, la trace d'entrées-sorties est inchangée. Hypothèses d'appelés : contrats de `xpad_step` et de `sha512` (`spec_of_sha512_len`) |
| `hmac_closed` | le même contrat sur la table concrète des fonctions, sans hypothèse d'appelé |
| `hmac_witness` | sur une mémoire concrète (RFC 4231, cas 1), l'appel termine et écrit le tag de la RFC, distinct de celui obtenu en inversant les deux bourrages |

Construire : `SB=<aizelin-secure-boot> B=<bedrock2 construit, compilateur compris> bedrock2/build.sh`. Il faut aussi `python3`. Révisions essayées : [aizelin-secure-boot](https://github.com/aizelin/aizelin-secure-boot) `313ba42` ; bedrock2 `f3d6551` construit par son `scripts/build-field.sh` (`B` est alors `$WORK/fiat/rupicola/bedrock2`), avec les correctifs bedrock2 0001 à 0009 et les correctifs riscv-coq d'[aizelin](https://github.com/aizelin/aizelin/tree/main/patches). `SB` doit contenir `spec_of_sha512_len` et `scripts/rocq-guard.py` ; il est lu, jamais modifié. Le script exige « Closed under the global context » et vérifie que des codes faussés (pour HMAC : bourrages inversés, longueur du hachage interne, complément de clé) font échouer la preuve.

Limites : preuve sur la sémantique source de bedrock2 (code machine : voir plus bas) ; pas de branchement au noyau. Clés de plus de 128 octets non traitées. Temps constant non prouvé. `hmac_sha512` seul n'efface rien : `buf`, `ob` et `ws` gardent au retour des valeurs dérivées de la clé (voir l'effacement plus bas).

## Rapport d'attestation en bedrock2

`attest_report(d, buf, ob, out, kp, ws)` ([`ReportCode.v`](../bedrock2/ReportCode.v)) lit un descripteur de neuf mots (clé, domaine, nonce, empreinte de 64 octets, sortie, et leurs longueurs), écrit le message d'`Encodage.v` dans `buf + 128`, appelle `hmac_sha512` et rend la longueur du message.

- `report_ok` ([`ReportMain.v`](../bedrock2/ReportMain.v)) : le tampon contient `Encodage.message`, `out` contient `Encodage.HMAC` de la clé sur ce message ; les entrées sont inchangées. `report_closed` ([`ReportClosed.v`](../bedrock2/ReportClosed.v)) : même contrat sur la table des fonctions, sans hypothèse d'appelé.
- `report_model` : pour un nonce de la largeur du modèle, le tampon contient l'encodage du rapport par le modèle et le tag écrit est son MAC.
- `report_ok` ne fixe aucune largeur de nonce et le code n'en contrôle aucune. Les messages signés avec une autre largeur sont couverts au niveau du modèle par `attest_ran_or_forgery_largeurs`, comme des messages authentifiés hors des étapes du modèle ; aucun théorème ne compose ce résultat avec l'exécution du code.
- Prémisses : zones mémoire disjointes et de la taille attendue, constantes K de SHA-512 présentes en `kp`, message de moins de 2^32 - 128 octets.
- Témoins : `report_run` (mémoire concrète, champs de toutes longueurs sous 2^30 au total), `report_witness` (valeurs de `Instance.Exemple`, tag aussi obtenu avec le module `hmac` de Python, différent de celui de l'encodage sans longueurs), `report_edges` (domaine, nonce et sortie vides).
- Contre-épreuves de `build.sh` : nonce et empreinte échangés, longueur de sortie omise ou fausse, longueur totale fausse, décalage du descripteur faux.

Non couvert : effacement de `buf`, `ob` et `ws` par `attest_report` seul (voir la section suivante) ; temps constant ; calcul de l'empreinte (fournie par l'appelant : 64 octets quelconques, rien ne prouve que c'est le SHA-512 de l'image) ; fraîcheur du nonce et exécution (modèle seulement) ; clés de plus de 128 octets ; sécurité de HMAC.

## Effacement des zones de travail

`attest_report_wiped(d, buf, ob, out, kp, ws)` ([`WipeCode.v`](../bedrock2/WipeCode.v)) appelle `attest_report`, puis met à zéro `buf` (128 octets + message), `ob` (192 octets) et `ws` (1024 octets).

- `attest_report_wiped_ok` ([`WipeMain.v`](../bedrock2/WipeMain.v)), mêmes prémisses que `report_ok` : même longueur rendue, `out` contient le même `Encodage.HMAC`, `buf`, `ob` et `ws` ne contiennent que des zéros ; descripteur, entrées, `kp` et le reste de la mémoire sont inchangés. `attest_report_wiped_closed` ([`WipeClosed.v`](../bedrock2/WipeClosed.v)) : sans hypothèse d'appelé.
- Témoin `wiped_witness` : mémoire concrète, `buf`, `ob` et `ws` non nuls avant l'appel. Contre-épreuves : longueur effacée trop courte, `ws` oublié, `ob` oublié.
- `kp` contient les constantes publiques de SHA-512 et `out` le tag rendu : ils ne sont pas effacés.
- Limite : la preuve porte sur la mémoire des zones citées, dans la sémantique source. Les registres et la pile du code compilé (variables locales de `sha512` comprises) ne sont pas effacés ni couverts.

## Code machine RV32IM de `attest_report_wiped`

[`WipeSize.v`](../bedrock2/WipeSize.v) : le compilateur prouvé de bedrock2 compile `attest_report_wiped` et ses appelés en 1630 instructions (6520 octets), pile requise 128 mots (512 octets).

`attest_report_wiped_riscv` ([`WipeRiscv.v`](../bedrock2/WipeRiscv.v)), par `compiler_correct_wp` : sur la machine RV32IM de riscv-coq, l'exécution de cette image atteint l'adresse de retour, avec la longueur du message dans `a0`, le tag dans `out`, des zéros dans `buf`, `ob` et `ws`, les entrées, `kp` et le reste des données inchangés, et aucune entrée-sortie.

Hypothèses (prémisses) :
- celles de `report_ok` sur les données (tailles, disjonction, `klen ≤ 128`, constantes K en `kp`) ;
- image chargée en `p_funcs`, exécutable, disjointe des données et de la pile ; au moins 128 mots de pile, `sp` en haut de pile ;
- `pc` sur la fonction (déplacement 5772), arguments dans les registres d'appel, `ra` aligné sur 4 ;
- le reste de `machine_ok` de bedrock2 (registres initialisés, pas de mémoire sur les adresses MMIO).

Axiomes : extensionnalité propositionnelle et fonctionnelle.

Témoin [`WipeRiscvWitness.v`](../bedrock2/WipeRiscvWitness.v) : `riscv_non_vide` énonce qu'il existe un état de la machine qui remplit les prémisses machine (`machine_ok` : image du code en 0x100000, pile de 128 mots en 0x200000, `sp` en haut ; `pc` sur la fonction, `ra` = 0x300000, arguments dans les registres d'appel), avec `buf`, `ob` et `ws` non nuls, et dont l'exécution atteint 0x300000 avec une mémoire `mH'` vérifiant `machine_ok` sur l'état final, où ces trois zones sont à zéro et `out` contient le tag de l'exemple. Deux cas fautifs sont refusés : pile plus courte d'un mot (`short_stack_refused`), aucun octet de code à l'adresse de chargement (`no_code_refused`).

Non couvert : le témoin ne montre qu'un état, construit à la main dans le modèle ; le modèle riscv-coq n'est pas le processeur du projet et l'image n'est chargée par aucun démarrage ; les registres appelant-sauvegardés et la pile ne sont pas effacés et peuvent garder des valeurs dérivées de la clé ; temps constant.

## Attestation avec mesure en bedrock2

`attest_measured(d, buf, ob, out, kp, ws)` ([`MeasureCode.v`](../bedrock2/MeasureCode.v)) lit un descripteur de onze mots (les neuf de `attest_report`, puis l'adresse et la longueur de l'image), écrit SHA-512 de l'image dans la zone d'empreinte du descripteur avec le `sha512` prouvé, puis appelle `attest_report`. L'image est lue seulement.

- `measured_ok` ([`MeasureMain.v`](../bedrock2/MeasureMain.v)) : la zone d'empreinte reçoit `Encodage.SHA512` de l'image présente en mémoire, quel que soit son contenu initial ; message et tag portent cette empreinte ; l'image est inchangée. `measured_closed` ([`MeasureClosed.v`](../bedrock2/MeasureClosed.v)) : sans hypothèse d'appelé.
- `measured_model` : le rapport signé est `Report nonce (H image) sortie` de l'instance `attest`, `image` étant celle en mémoire.
- Prémisses : celles du rapport, zone de l'image comprise dans les zones deux à deux disjointes ; descripteur dont les longueurs sont exactes ; clé de 128 octets au plus ; `ws` de 1024 octets.
- Témoins : `measured_witness` (« programme » : tag de `report_witness` ; « programmf » : autre empreinte, autre tag ; calcul sur ces deux images, pas un énoncé général), `measured_edges` (image vide).
- Contre-épreuves de `build.sh` : longueur ou adresse de l'image fausse, empreinte non recalculée.

Limite : la preuve dit que l'empreinte est celle de la zone désignée par le descripteur, pas que cette zone est le code que le processeur exécute (rôle du noyau). `attest_measured` seul n'efface rien et n'a pas de théorème sur le code machine (voir la section suivante) ; le temps constant n'est pas couvert.

## Attestation réunie : mesurer, signer, effacer

`attest_measured_wiped(d, buf, ob, out, kp, ws)` ([`FullCode.v`](../bedrock2/FullCode.v)) appelle `attest_measured`, puis met à zéro `buf` (128 octets + message), `ob` (192 octets) et `ws` (1024 octets). `sha512` travaille sur l'image dans `ws` (mots, états, bloc de bourrage) : l'effacement de `ws` couvre ces zones.

- `attest_measured_wiped_ok` ([`FullMain.v`](../bedrock2/FullMain.v)) : la zone d'empreinte reçoit `Encodage.SHA512` de l'image, `out` contient `Encodage.HMAC` de la clé sur le message qui porte cette empreinte, `buf`, `ob` et `ws` ne contiennent que des zéros ; descripteur, clé, image, entrées, `kp` et le reste de la mémoire sont inchangés. `attest_measured_wiped_closed` ([`FullClosed.v`](../bedrock2/FullClosed.v)) : sans hypothèse d'appelé.
- [`FullSize.v`](../bedrock2/FullSize.v) : 1709 instructions RV32IM (6836 octets), pile requise 149 mots (596 octets).
- `attest_measured_wiped_riscv` ([`FullRiscv.v`](../bedrock2/FullRiscv.v)) : sur la machine RV32IM de riscv-coq, l'exécution de cette image atteint l'adresse de retour avec les mêmes garanties, la longueur du message dans `a0` et aucune entrée-sortie.
- Témoin de machine [`FullRiscvWitness.v`](../bedrock2/FullRiscvWitness.v) : `full_riscv_non_vide` énonce qu'il existe un état de la machine qui remplit les prémisses machine (`machine_ok` : image du code en 0x100000, pile de 149 mots en 0x200000, `sp` en haut ; `pc` sur la fonction, `ra` = 0x300000, arguments dans les registres d'appel), avec `buf`, `ob` et `ws` non nuls et l'image à mesurer en place, et dont l'exécution atteint 0x300000 avec une mémoire `mH'` vérifiant `machine_ok` sur l'état final, où ces trois zones sont à zéro, l'image intacte et `out` contient le tag de l'exemple. Cas fautifs refusés : pile plus courte d'un mot, aucun octet de code à l'adresse de chargement.
- Témoin `full_witness` (mémoire concrète, `buf`, `ob` et `ws` non nuls avant l'appel ; « programme » et « programmf » donnent deux empreintes et deux tags). Contre-épreuves : `ws` non effacé, `ob` non effacé, `buf` effacé trop court, appel à `attest_measured` omis.

Prémisses :
- descripteur de onze mots, zones deux à deux disjointes (image et clé comprises), longueurs du descripteur exactes, clé de 128 octets au plus ;
- `buf` de 128 octets + message, avec 128 + message < 2^32 ; `ob` 192 octets, `out` 64, `ws` 1024, zone d'empreinte 64 ; constantes K de SHA-512 en `kp` ;
- code machine : image du code chargée en `p_funcs`, exécutable, disjointe des données et de la pile ; au moins 149 mots de pile, `sp` en haut de pile ; `pc` au déplacement 6180, arguments dans les registres d'appel, `ra` aligné sur 4 ; le reste de `machine_ok`.

Axiomes : aucun pour le contrat source ; extensionnalité propositionnelle et fonctionnelle pour le code machine.

Non couvert :
- `attest_measured_wiped` seul n'efface ni la pile ni les registres (voir la section suivante) ; `kp` et `out` ne sont pas effacés ;
- fraîcheur du nonce : le programme signe le nonce reçu sans le contrôler ;
- la sortie signée est fournie par l'appelant : rien ne prouve qu'elle vient de l'exécution de l'image mesurée ;
- clés de plus de 128 octets (voir « Clés de longueur quelconque ») ;
- la sécurité de HMAC et de SHA-512 est supposée, pas prouvée ;
- le témoin de machine de cette section ne montre qu'un état, construit à la main dans le modèle ;
- le modèle riscv-coq n'est pas le processeur du projet ; aucun démarrage ne charge le code ; l'empreinte est celle de la zone désignée par le descripteur, pas forcément du code exécuté ;
- temps constant ; raccord au modèle `attest` énoncé pour `attest_measured` (`measured_model`) seulement.

## Effacement de la pile et des registres

[`CleanCode.v`](../bedrock2/CleanCode.v) : une enveloppe RV32IM de 170 instructions, écrite à la main et placée juste après l'image d'`attest_measured_wiped` (entrée au déplacement 6836). Elle sauve `ra`, appelle la fonction, recharge `ra`, écrit zéro dans les 150 mots sous `sp`, met à zéro les registres sauvegardés par l'appelant autres que `ra` et `a0` (`t0`-`t6`, `a1`-`a7`), puis retourne. Le compilateur et les énoncés précédents sont inchangés.

`attest_clean_riscv` ([`CleanRiscv.v`](../bedrock2/CleanRiscv.v)) : sur la machine RV32IM de riscv-coq, l'exécution depuis l'entrée de l'enveloppe atteint l'adresse de retour avec :
- les garanties d'`attest_measured_wiped_riscv` sur les données, et aucune entrée-sortie ;
- les 600 octets de pile à zéro ;
- `a0` = longueur du message, `ra` et `sp` rendus à l'appelant, les autres registres sauvegardés par l'appelant à zéro, les registres sauvegardés par l'appelé à leur valeur d'entrée.

Prémisses : celles d'`attest_measured_wiped_riscv`, avec l'image et l'enveloppe chargées en `p_funcs`, `pc` au déplacement 6836 et une pile d'exactement 600 octets sous `sp` (le reste de la pile de l'appelant fait partie du cadre `Rdata`, donc reste intact). La trace de fuite n'est pas dans la conclusion.

Axiomes : extensionnalité propositionnelle et fonctionnelle.

Témoin [`CleanRiscvWitness.v`](../bedrock2/CleanRiscvWitness.v) : `clean_riscv_non_vide` énonce qu'il existe un état qui remplit les prémisses machine, pile à 0xaa et registres de travail non nuls, et dont l'exécution atteint 0x300000 avec la pile et les registres de travail à zéro. Cas fautif : sans octet de code à l'adresse de chargement, `machine_ok` est réfuté (`clean_no_code_refused`). `clean_short_stack_refused` dit seulement qu'une pile plus courte d'un mot ne remplit pas la prémisse de taille ; aucune exécution n'y est étudiée. Contre-épreuves de `build.sh` : la preuve ne passe plus si un registre n'est pas effacé, si un mot de pile ne l'est pas ou si l'effacement de la pile est omis ; pour la pile, elle échoue dès la lecture du code de l'enveloppe.

Non couvert : CSR et état interne d'un processeur réel (caches, tampons, pipeline) ; une interruption qui copie les registres ailleurs ; un arrêt avant la fin ; `kp` (constantes publiques) et `out` (le tag), non effacés ; la trace de fuite ; la clé elle-même, que l'appelant conserve ; temps constant. Le modèle riscv-coq n'est pas le processeur du projet.

## Clés de longueur quelconque

`attest_any_key(d, buf, ob, out, kp, ws, hk)` ([`AnyKeyCode.v`](../bedrock2/AnyKeyCode.v)) remplace le temps de l'appel une clé de plus de 128 octets par son SHA-512, rangé dans `hk` (64 octets), comme le demande la norme HMAC, appelle `attest_measured_wiped`, rétablit le descripteur et met `hk` à zéro.

- `attest_any_key_ok` ([`AnyKeyMain.v`](../bedrock2/AnyKeyMain.v)) : mêmes garanties qu'`attest_measured_wiped`, sans borne de 128 octets ; `out` contient `Encodage.HMAC` de la clé donnée ; descripteur et clé inchangés ; `hk` ne contient que des zéros au retour. `attest_any_key_closed` ([`AnyKeyClosed.v`](../bedrock2/AnyKeyClosed.v)) : sans hypothèse d'appelé.
- [`AnyKeySize.v`](../bedrock2/AnyKeySize.v) : 1800 instructions RV32IM (7200 octets), pile requise 170 mots (680 octets).
- `attest_any_key_riscv` ([`AnyKeyRiscv.v`](../bedrock2/AnyKeyRiscv.v)) : mêmes garanties sur la machine RV32IM de riscv-coq. Témoin `any_riscv_non_vide` ([`AnyKeyRiscvWitness.v`](../bedrock2/AnyKeyRiscvWitness.v)) : clé de 131 octets ; cas fautifs refusés : pile plus courte d'un mot, aucun octet de code.
- Témoin `any_key_witness` : clés de 32 octets (00 à 1f) et de 128, 129 et 131 octets (0xaa ; 131 : longueur du cas 6 de la RFC 4231), zones de travail non nulles. Tronquer à 128 octets les clés de 129 et 131 octets change le tag. Contre-épreuves : seuil à 200, 129 ou 127, longueur non remplacée par 64, `hk` non effacé, adresse ou longueur de la clé non rétablie dans le descripteur.

Prémisses : celles d'`attest_measured_wiped` sans la borne sur la clé, plus 64 octets `hk` disjoints des autres zones. La longueur de la clé tient sur un mot (moins de 2^32 octets), seule borne du contrat de `sha512`. Axiomes : aucun pour le contrat source ; extensionnalité propositionnelle et fonctionnelle pour le code machine.

Non couvert : `attest_any_key` seul n'efface ni la pile ni les registres (le premier `sha512` porte sur la clé ; voir la section suivante) ; temps constant (la durée dépend de la longueur de la clé) ; les autres limites d'`attest_measured_wiped`.

## Effacement de la pile et des registres, clés de toute longueur

[`AnyCleanCode.v`](../bedrock2/AnyCleanCode.v) : la même enveloppe autour d'`attest_any_key` : 191 instructions, placées après l'image (entrée au déplacement 7200), 171 mots de pile mis à zéro (la pile du code compilé et le mot de `ra`), mêmes registres mis à zéro.

`attest_any_key_clean_riscv` ([`AnyCleanRiscv.v`](../bedrock2/AnyCleanRiscv.v)) : mêmes conclusions qu'`attest_clean_riscv`, sans borne de 128 octets sur la clé, avec `hk` à zéro et 684 octets de pile à zéro. Prémisses : celles d'`attest_any_key_riscv`, avec l'image et l'enveloppe chargées en `p_funcs`, `pc` au déplacement 7200 et une pile d'exactement 684 octets sous `sp`. Axiomes : extensionnalité propositionnelle et fonctionnelle.

Témoin [`AnyCleanRiscvWitness.v`](../bedrock2/AnyCleanRiscvWitness.v) : deux états de départ avec une clé de 131 octets en mémoire, désignée par le descripteur, une pile à 0xaa et des registres de travail non nuls. `any_clean_riscv_non_vide` : la mémoire ne contient que le code, la pile et les zones de l'appel. `any_clean_riscv_cadre_non_vide` : elle contient aussi 64 octets de données de l'appelant (`Rdata`) et une boucle `jal 0, 0` à l'adresse de retour (`Rexec`), toujours présentes à l'arrivée. Cas fautif : aucun octet de code (`any_clean_no_code_refused`). `any_clean_short_stack_refused` dit seulement qu'une pile plus courte d'un mot ne remplit pas la prémisse de taille. Contre-épreuves de `build.sh` : un registre non effacé, un mot de pile non effacé, effacement de la pile omis ; la preuve échoue dès la lecture du code de l'enveloppe, avant le théorème. Limites des témoins : le cadre `R` est vide dans les deux, et l'exécution de la boucle après le retour n'est pas montrée.

Non couvert : CSR et état interne d'un processeur réel (caches, tampons, pipeline) ; une interruption qui copie les registres ou la pile ailleurs ; un arrêt avant la fin ; `kp` et `out`, non effacés ; la trace de fuite ; la clé, que l'appelant conserve ; temps constant (la durée dépend de la longueur de la clé) ; une pile plus grande que 684 octets n'est pas effacée au-delà ; les témoins ne montrent que deux états. Le modèle riscv-coq n'est pas le processeur du projet et aucun démarrage ne charge le code.
