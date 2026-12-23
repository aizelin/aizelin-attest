# aizelin-attest

**Français** · [English](README.md)

Modèle en Rocq d'un protocole d'attestation : un vérificateur envoie un nonce, une machine mesure un programme, l'exécute et renvoie (nonce, empreinte, sortie, tag).

**Le lien avec le processeur n'est pas prouvé.** La « machine » est une règle de transition du modèle, pas un matériel ni un logiciel.

## Compiler

Rocq 9.2, aucune autre dépendance : `bash scripts/build.sh`

## Prouvé

Message authentifié : `domaine ‖ nonce ‖ empreinte ‖ longueur ‖ sortie`. L'attaquant choisit le programme chargé, le nonce fourni à la machine et le (rapport, tag) remis au vérificateur.

| Théorème | Énoncé |
|---|---|
| `encode_inj` | l'encodage est injectif à largeurs de nonce et d'empreinte fixées |
| `accepted_report_ran` | rapport accepté : défi, chargement d'un `p` avec ce nonce, exécution de `p` produisant la sortie, acceptation, dans cet ordre ; `H p = H p0` |
| `accepted_report_ran_p0` | collision sur `H` avec `p0`, ou bien `p0` a tourné |
| `accepted_once` | un nonce n'est accepté qu'une fois |
| `honest_run_accepted` | une session honnête est acceptée et vérifie les hypothèses |

Axiomes : aucun (`Print Assumptions` : « Closed under the global context » pour les 17 résultats listés à la fin de `proofs/Temoins.v`).

## Hypothèses des théorèmes (prémisses, jamais démontrées)

- `Unforgeable` : un tag valide accepté porte sur un message que la machine a authentifié auparavant.
- `Unpredictable` : le nonce d'un défi n'a pas été fourni à la machine avant ce défi (un nonce réutilisé la viole).
- Résistance aux collisions de `H` : non supposée, la collision est une branche de la conclusion.
- Vérificateur : compare nonce, empreinte et tag.
- Machine (règles de `step`) : lit un nonce de largeur fixe, mesure au chargement, exécute le code mesuré, n'émet un tag qu'après exécution.

## Nécessité (`proofs/Temoins.v`)

| Garantie retirée | Contre-exemple |
|---|---|
| comparaison du nonce | `no_nonce_replay` |
| nonce imprévisible | `predictable_nonce_replay` |
| MAC inforgeable | `forged_tag` |
| vérification du tag | `no_tag_modified_output` |
| comparaison de l'empreinte | `no_meas_other_program` |
| code exécuté = code mesuré | `late_write_attack` |
| largeur fixe du nonce côté machine | `var_width_splice` |
| absence de collision | `collision_other_program` |

Refus par le vérificateur complet : `modified_output_rejected`, `other_program_rejected`, `replayed_report_rejected`.

## Non prouvé

- Aucun lien avec un processeur, un jeu d'instructions, une image mémoire ou un code exécutable ; les règles de `step` sont des obligations à décharger.
- La confidentialité de la clé et son usage exclusif par l'étape d'exécution sont inscrits dans le modèle, pas démontrés.
- Ni HMAC ni SHA-512 ne sont spécifiés ou implémentés : `mac` et `H` sont abstraits (empreinte de largeur fixe).
- `Unforgeable` est une idéalisation symbolique, sans borne de calcul ni probabilité.
- Un seul programme chargé à la fois, exécution atomique, `Exec` abstrait, octets non bornés.
- Le préfixe de domaine n'a aucun rôle : le modèle n'a pas d'autre usage de la clé.
- Sûreté seulement : rien sur la vivacité, les canaux auxiliaires, les fautes ou l'accès physique.

## Licence
[Apache License 2.0](LICENSE) : usage libre, y compris commercial ; licence de brevets incluse.
