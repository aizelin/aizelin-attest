<div align="center">

# aizelin-attest

**Français** · [English](README.md)

**Un protocole d'attestation, modélisé et prouvé en Rocq, avec le code prouvé de son rapport.**<br/>
Si le vérifieur accepte un rapport, un programme ayant l'empreinte attendue a vraiment tourné, à condition que le tag soit infalsifiable et le nonce impossible à deviner.

[![Licence : Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue)](LICENSE)
![Rocq 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![Portée : modèle et code du rapport](https://img.shields.io/badge/port%C3%A9e-mod%C3%A8le%20%2B%20code%20du%20rapport-283272)

[En bref](#en-bref) · [Protocole](#le-protocole) · [Théorèmes](#ce-qui-est-prouvé) · [Hypothèses](#ce-qui-est-supposé) · [Nécessité](#pourquoi-chaque-contrôle-est-nécessaire) · [Limites](#ce-qui-nest-pas-prouvé) · [Compilation](#compilation)

</div>

---

> [!IMPORTANT]
> **Le lien avec un processeur n'est pas prouvé.** La « machine » du protocole est une règle de transition du modèle, ni du matériel ni du logiciel. Le code de `bedrock2/` calcule la mesure et le tag ; aucun théorème ne dit que l'image mesurée est le code exécuté, ni que la sortie signée vient de son exécution.

## En bref

| | |
|---|---|
| **Ce que c'est** | Un modèle Rocq d'attestation à distance : un vérifieur envoie un nonce, une machine mesure un programme, l'exécute et rend (nonce, mesure, sortie, tag). Avec lui, du code bedrock2 qui mesure une image, écrit le rapport, le signe par HMAC-SHA-512 et efface ses zones de travail |
| **Ce qui est prouvé** | Dans le modèle, un rapport accepté implique qu'un programme ayant l'empreinte attendue a tourné après le défi et a produit cette sortie, sous les deux hypothèses ci-dessous. Le code calcule l'empreinte et le tag spécifiés, jusqu'aux instructions RV32IM |
| **Ce qui est supposé** | Un tag infalsifiable et un nonce imprévisible, prémisses explicites des théorèmes |
| **Axiomes** | Aucun pour le modèle, l'instance HMAC-SHA-512 et les contrats du source bedrock2. Extensionnalité propositionnelle et fonctionnelle pour les théorèmes sur le code RV32IM |
| **Ce qui manque** | Tout lien avec un vrai processeur, et toute preuve de la sécurité de HMAC-SHA-512 |

## Le protocole

<p align="center">
  <img alt="Fonctionnement du protocole aizelin-attest : le vérifieur envoie un nonce à travers un attaquant, la machine mesure le programme, l'exécute et signe le rapport ; Rocq prouve qu'un rapport accepté implique qu'un programme ayant l'empreinte attendue a tourné, sous hypothèses explicites" src="docs/img/how-it-works.fr.svg" width="640">
</p>

L'attaquant est au milieu. Il choisit le programme chargé, le nonce donné à la machine et le couple (rapport, tag) remis au vérifieur. Le message authentifié est `domaine ‖ nonce ‖ mesure ‖ longueur ‖ sortie`, en octets.

## Ce qui est prouvé

### Le modèle du protocole

| Théorème | Énoncé |
|---|---|
| `accepted_report_ran` | sous `Unforgeable` et `Unpredictable`, un rapport accepté implique, dans cet ordre : le défi, le chargement d'un `p` avec ce nonce, l'exécution de `p` qui produit la sortie, l'acceptation ; et `H p = H p0` |
| `accepted_report_ran_p0` | sous les mêmes hypothèses, soit `p0` a tourné, soit un `p ≠ p0` tel que `H p = H p0` a été chargé et exécuté pendant la session |
| `accepted_ran_or_forgery` | sous `Unpredictable` seulement, sans hypothèse sur le MAC : une falsification (tag valide sur un message que la machine n'avait pas authentifié), ou un `p ≠ p0` tel que `H p = H p0` a tourné pendant la session, ou bien `p0` a tourné |
| `accepted_once` | sous `Unforgeable` et `Unpredictable`, un nonce n'est accepté qu'une fois |
| `encode_inj` | l'encodage est injectif à largeurs de nonce et de mesure fixées |
| `honest_run_accepted` | une session honnête est acceptée et satisfait les hypothèses : les théorèmes ne sont pas vides |

`p0` est le programme attendu et `H` l'empreinte utilisée pour la mesure. « Pendant la session » veut dire après le défi et avant qu'une acceptation consomme son nonce. Le vérifieur complet refuse aussi une sortie modifiée, un autre programme et un rapport rejoué : `modified_output_rejected`, `other_program_rejected`, `replayed_report_rejected`.

### HMAC-SHA-512 et le message concret

L'instance `attest` prend `H` = SHA-512 de l'image du programme et `mac` = HMAC-SHA-512. Son message porte toutes les longueurs, sur 8 octets : `long8(dom) ‖ dom ‖ long8(nonce) ‖ long8(mesure) ‖ nonce ‖ mesure ‖ long8(sortie) ‖ sortie`.

| Théorème | Énoncé |
|---|---|
| `rfc4231_1` à `rfc4231_7` | les sept vecteurs HMAC-SHA-512 de la RFC 4231, calculés dans Rocq |
| `message_inj` | l'encodage est injectif, largeurs libres (domaine, nonce et mesure de moins de 2^64 octets) |
| `domain_separation` | deux domaines distincts ne donnent jamais le même message |
| `nolen_collision` | sans les longueurs, deux domaines distincts donnent le même message et le même tag |
| `attest_ran_or_forgery` | sous `Unpredictable`, avec une clé qui sert aussi à des messages `long8(dom') ‖ dom' ‖ …`, `dom' ≠ dom` (domaines de moins de 2^64 octets), un rapport accepté implique : une falsification de HMAC-SHA-512 (message authentifié nulle part), ou une autre image de même empreinte SHA-512 a tourné pendant la session, ou bien l'image attendue a tourné |
| `attest_ran_or_forgery_largeurs` | même conclusion quand la clé peut aussi avoir authentifié des messages du même domaine à nonce d'une autre largeur que celle du modèle (`AutreLargeur`), pour une largeur de modèle de moins de 2^64 octets ; ses prémisses sont remplies par `Exemple.other_width_premises` |
| `same_domain_reuse` | si un autre usage de la clé emploie le même domaine, un rapport est accepté sans exécution, son message étant authentifié par cet usage : la conclusion de `attest_ran_or_forgery` est alors fausse |
| `attest_honest` | une session honnête est acceptée et satisfait `Unforgeable` et `Unpredictable` |

### Code du rapport en bedrock2 et RV32IM

Chaque fonction a un contrat sans hypothèse d'appelé : l'appel termine, écrit les octets spécifiés et laisse inchangée la mémoire hors de ses zones de sortie et de travail. Les théorèmes RV32IM portent sur le binaire produit par le compilateur prouvé de bedrock2, sur la machine de riscv-coq ; pour mettre à zéro la pile et les registres, une courte enveloppe écrite à la main s'y ajoute, prouvée avec lui.

| Fonction | Ce qu'elle fait | Contrat source | Théorème RV32IM |
|---|---|---|---|
| `hmac_sha512` | HMAC-SHA-512, clé de 128 octets au plus | `hmac_closed` | aucun |
| `attest_report` | écrit le message et son tag, avec une empreinte fournie par l'appelant | `report_closed` | aucun |
| `attest_report_wiped` | de même, puis met à zéro les zones de travail | `attest_report_wiped_closed` | `attest_report_wiped_riscv` |
| `attest_measured` | calcule le SHA-512 de l'image, puis le rapport | `measured_closed` | aucun |
| `attest_measured_wiped` | de même, puis met à zéro les zones de travail | `attest_measured_wiped_closed` | `attest_measured_wiped_riscv` ; avec la pile et les registres mis à zéro : `attest_clean_riscv` |
| `attest_any_key` | de même pour une clé de toute longueur (moins de 2^32 octets) | `attest_any_key_closed` | `attest_any_key_riscv` ; avec la pile et les registres mis à zéro : `attest_any_key_clean_riscv` |

- `measured_model` relie le code au modèle : le message et le tag écrits par `attest_measured` sont ceux de l'instance `attest` pour l'image en mémoire, quand le nonce a la largeur du modèle (le code ne la contrôle pas).
- Chaque théorème RV32IM est accompagné d'un état de départ concret qui remplit ses prémisses ; sans le code en mémoire, ces prémisses sont réfutées. Des variantes faussées du code font échouer les preuves.
- Prémisses (zones, pile, registres, chargement), tailles de code, témoins et limites de chaque fonction : [docs/bedrock2.md](docs/bedrock2.md).

## Ce qui est supposé

Ce sont des prémisses des théorèmes. Elles ne sont jamais prouvées ici.

- **`Unforgeable`** : un tag valide accepté porte sur un message que la machine a authentifié plus tôt. Elle porte sur une trace donnée et n'est pas prouvée pour HMAC. Quantifiée sur toutes les traces, elle est fausse pour tout `mac` (`unforgeable_not_invariant`) ; avec des tags de 64 octets, des collisions existent (`hmac_collision`) et une seule suffit à la violer (`collision_breaks_unforgeable`). `accepted_ran_or_forgery` et `attest_ran_or_forgery` s'en passent.
- **`Unpredictable`** : le nonce d'un défi n'a pas été donné à la machine avant ce défi. Un nonce réutilisé casse cette hypothèse.
- **Le vérifieur** compare le nonce, la mesure et le tag.
- **La machine** (règles de `step`) lit un nonce de largeur fixe, mesure au chargement, exécute le code mesuré et n'émet un tag qu'après une exécution. La largeur fixe est nécessaire avec l'encodage sans longueur du nonce (`var_width_splice`) ; avec le message concret, `attest_ran_or_forgery_largeurs` admet les signatures d'autres largeurs.

La résistance aux collisions de `H` n'est *pas* supposée. Une empreinte de largeur fixe sur des programmes de toute longueur a toujours des collisions : `accepted_report_ran_p0` garde donc comme cas possible un autre programme de même empreinte, et le désigne comme celui qui a tourné pendant la session. Que personne ne sache trouver un tel programme est une propriété attendue de SHA-512, pas prouvée ici.

## Pourquoi chaque contrôle est nécessaire

Pour chaque garantie, `proofs/Temoins.v` prouve un contre-exemple : sans elle, une attaque passe.

| Garantie retirée | Contre-exemple |
|---|---|
| comparaison du nonce | `no_nonce_replay` |
| nonce imprévisible | `predictable_nonce_replay` |
| MAC infalsifiable | `forged_tag` |
| vérification du tag | `no_tag_modified_output` |
| comparaison de la mesure | `no_meas_other_program` |
| code exécuté = code mesuré | `late_write_attack` |
| largeur de nonce fixe côté machine | `var_width_splice` |
| absence de collision | `collision_other_program` |

## Ce qui n'est pas prouvé

- Aucun lien entre la machine du modèle et un processeur. Les règles de `step` sont des obligations qui restent à démontrer. La machine de riscv-coq n'est pas le processeur d'Aizelin, et aucun démarrage ne charge le code du rapport.
- Le code du rapport signe le nonce et la sortie qu'il reçoit : la fraîcheur du nonce et l'origine de la sortie n'existent que dans le modèle. L'empreinte est celle de la zone désignée par l'appelant, pas forcément celle du code exécuté.
- Le secret de la clé et son usage réservé à l'étape d'exécution sont dans le modèle, pas prouvés. Dans l'instance `attest`, les autres usages de la clé sont une liste de messages, pas des étapes du modèle ; qu'ils portent un autre domaine avec le même cadrage (`Foreign`) est une prémisse, et un autre domaine sans ce cadrage ne suffit pas.
- La sécurité de HMAC-SHA-512 et de SHA-512 : aucune borne de calcul ni probabilité. Falsification et collision restent des branches de la conclusion.
- Le temps constant n'est pas prouvé, et la durée d'`attest_any_key` dépend de la longueur de la clé.
- Un seul programme chargé à la fois, exécution atomique, `Exec` abstrait.
- Sûreté seulement : rien sur la vivacité du protocole, les canaux auxiliaires, les fautes ou l'accès physique.

## Compilation

Modèle, instance et contre-exemples, avec Rocq 9.2, sa bibliothèque standard et `python3` :

```sh
git clone https://github.com/aizelin/aizelin-attest.git
cd aizelin-attest
bash scripts/build.sh
```

Le script exige « Closed under the global context » pour les 48 résultats qu'il contrôle.

Le code de `bedrock2/` a son propre script, qui demande [aizelin-secure-boot](https://github.com/aizelin/aizelin-secure-boot) et un bedrock2 construit avec son compilateur ([révisions essayées](docs/bedrock2.md#hmac-sha-512-en-bedrock2)) :

```sh
SB=<aizelin-secure-boot> B=<bedrock2 construit> bash bedrock2/build.sh
```

| Chemin | Contenu |
|---|---|
| `proofs/Protocole.v` | le modèle, les hypothèses et les théorèmes principaux |
| `proofs/Temoins.v` | les contre-exemples et les refus |
| `proofs/Hmac.v`, `TestHmac.v` | HMAC-SHA-512 et les vecteurs de la RFC 4231 |
| `proofs/Encodage.v`, `Instance.v` | le message concret et l'instance `attest` |
| `spec/` | SHA-512, repris d'aizelin-secure-boot |
| `bedrock2/` | le code du rapport, ses preuves et ses témoins |

## Contribuer, citer

Une hypothèse oubliée, une phrase plus forte que la preuve ? Ouvrez une [issue](https://github.com/aizelin/aizelin-attest/issues/new/choose), en français ou en anglais. Pour citer ce travail : [CITATION.cff](CITATION.cff).

## Projets liés

Fait partie d'[Aizelin](https://github.com/aizelin/aizelin), un ordinateur RISC-V avec des preuves formelles (portée et écarts ouverts dans son README). Le code du rapport appelle le SHA-512 prouvé dans [aizelin-secure-boot](https://github.com/aizelin/aizelin-secure-boot), qui prouve aussi Ed25519 et ChaCha20-Poly1305 pour RV32IM.

## Licence

[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets comprise. Voir [NOTICE](NOTICE). `spec/Sha512.v` et `spec/Hex.v` viennent d'aizelin-secure-boot (The Aizelin authors, Apache-2.0, [`spec/LICENSE`](spec/LICENSE)), sans modification du code ; un commentaire de `Hex.v` est corrigé.
