<div align="center">

# aizelin-attest

**Français** · [English](README.md)

**Un protocole d'attestation, modélisé et prouvé en Rocq.**<br/>
Si le vérifieur accepte un rapport, un programme ayant l'empreinte attendue a vraiment tourné, à condition que le tag soit infalsifiable et le nonce impossible à deviner.

[![Licence : Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue)](LICENSE)
![Rocq 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![Portée : modèle seul](https://img.shields.io/badge/port%C3%A9e-mod%C3%A8le%20seul-283272)

[En bref](#en-bref) · [Protocole](#le-protocole) · [Théorèmes](#ce-qui-est-prouvé) · [Hypothèses](#ce-qui-est-supposé) · [Nécessité](#pourquoi-chaque-contrôle-est-nécessaire) · [Limites](#ce-qui-nest-pas-prouvé) · [Compilation](#compilation)

</div>

---

> [!IMPORTANT]
> **Le lien avec un processeur n'est pas prouvé.** La « machine » est une règle de transition du modèle, ni du matériel ni du logiciel.

## En bref

| | |
|---|---|
| **Ce que c'est** | Un modèle Rocq d'attestation à distance : un vérifieur envoie un nonce, une machine mesure un programme, l'exécute et rend (nonce, mesure, sortie, tag) |
| **Ce qui est prouvé** | Un rapport accepté implique qu'un programme ayant l'empreinte attendue a tourné après le défi et a produit cette sortie, sous les deux hypothèses ci-dessous |
| **Ce qui est supposé** | Un tag infalsifiable et un nonce imprévisible, prémisses explicites des théorèmes |
| **Axiomes** | Aucun : `Print Assumptions` répond « Closed under the global context » pour les 17 résultats listés à la fin de `proofs/Temoins.v` |
| **Ce qui manque** | Tout lien avec une vraie machine, ainsi qu'un vrai MAC et une vraie empreinte |

## Le protocole

<p align="center">
  <img alt="Fonctionnement du protocole aizelin-attest : le vérifieur envoie un nonce à travers un attaquant, la machine mesure le programme, l'exécute et signe le rapport ; Rocq prouve qu'un rapport accepté implique qu'un programme ayant l'empreinte attendue a tourné, sous hypothèses explicites" src="docs/img/how-it-works.fr.svg" width="640">
</p>

L'attaquant est au milieu. Il choisit le programme chargé, le nonce donné à la machine et le couple (rapport, tag) remis au vérifieur. Le message authentifié est `domaine ‖ nonce ‖ mesure ‖ longueur ‖ sortie`.

## Ce qui est prouvé

| Théorème | Énoncé |
|---|---|
| `accepted_report_ran` | un rapport accepté implique, dans cet ordre : le défi, le chargement d'un `p` avec ce nonce, l'exécution de `p` qui produit la sortie, l'acceptation ; et `H p = H p0` |
| `accepted_report_ran_p0` | soit `p0` a tourné, soit un `p ≠ p0` tel que `H p = H p0` a été chargé et exécuté pendant la session |
| `accepted_once` | un nonce n'est accepté qu'une fois |
| `encode_inj` | l'encodage est injectif à largeurs de nonce et de mesure fixées |
| `honest_run_accepted` | une session honnête est acceptée et satisfait les hypothèses : les théorèmes ne sont pas vides |

`p0` est le programme attendu et `H` l'empreinte utilisée pour la mesure. Le vérifieur complet refuse aussi une sortie modifiée, un autre programme et un rapport rejoué : `modified_output_rejected`, `other_program_rejected`, `replayed_report_rejected`.

## Ce qui est supposé

Ce sont des prémisses des théorèmes. Elles ne sont jamais prouvées ici.

- **`Unforgeable`** : un tag valide accepté porte sur un message que la machine a authentifié plus tôt.
- **`Unpredictable`** : le nonce d'un défi n'a pas été donné à la machine avant ce défi. Un nonce réutilisé casse cette hypothèse.
- **Le vérifieur** compare le nonce, la mesure et le tag.
- **La machine** (règles de `step`) lit un nonce de largeur fixe, mesure au chargement, exécute le code mesuré et n'émet un tag qu'après une exécution.

La résistance aux collisions de `H` n'est *pas* supposée. Une empreinte de largeur fixe sur des programmes de toute longueur a toujours des collisions : `accepted_report_ran_p0` garde donc comme cas possible un autre programme de même empreinte, et le désigne comme celui qui a tourné pendant la session. Que personne ne sache trouver un tel programme est une propriété d'une vraie empreinte, hors de ce modèle.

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

- Aucun lien avec un processeur, un jeu d'instructions, une image mémoire ou du code exécutable. Les règles de `step` sont des obligations qui restent à démontrer.
- Le secret de la clé et son usage réservé à l'étape d'exécution sont dans le modèle, pas prouvés.
- Ni HMAC ni SHA-512 ne sont spécifiés ou implémentés : `mac` et `H` sont abstraits (mesure de largeur fixe).
- `Unforgeable` est une idéalisation symbolique, sans borne de calcul ni probabilité.
- Un seul programme chargé à la fois, exécution atomique, `Exec` abstrait, octets non bornés.
- Le préfixe de domaine ne joue aucun rôle : le modèle n'a pas d'autre usage de la clé.
- Sûreté seulement : rien sur la vivacité, les canaux auxiliaires, les fautes ou l'accès physique.

## Compilation

Rocq 9.2, sans autre dépendance :

```sh
git clone https://github.com/aizelin/aizelin-attest.git
cd aizelin-attest
bash scripts/build.sh
```

| Fichier | Contenu |
|---|---|
| `proofs/Protocole.v` | le modèle, les hypothèses et les théorèmes principaux |
| `proofs/Temoins.v` | les contre-exemples, les refus et le relevé des axiomes |

## Contribuer, citer

Une hypothèse oubliée, une phrase plus forte que la preuve ? Ouvrez une [issue](https://github.com/aizelin/aizelin-attest/issues/new/choose), en français ou en anglais. Pour citer ce travail : [CITATION.cff](CITATION.cff).

## Projets liés

Fait partie d'[Aizelin](https://github.com/aizelin/aizelin), un ordinateur RISC-V formellement vérifié. Voir aussi [aizelin-secure-boot](https://github.com/aizelin/aizelin-secure-boot) : Ed25519, SHA-512 et ChaCha20-Poly1305 prouvés pour RV32IM. Aucun théorème ne relie les deux.

## Licence

[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets comprise. Voir [NOTICE](NOTICE).
