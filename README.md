<div align="center">

# aizelin-attest

[Français](README.fr.md) · **English**

**An attestation protocol, modelled and proved in Rocq.**<br/>
If the verifier accepts a report, a program with the expected hash really ran, provided the tag cannot be forged and the nonce cannot be guessed.

[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)
![Rocq 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![Scope: model only](https://img.shields.io/badge/scope-model%20only-283272)

[At a glance](#at-a-glance) · [Protocol](#the-protocol) · [Theorems](#what-is-proved) · [Hypotheses](#what-is-assumed) · [Necessity](#why-each-check-is-needed) · [Limits](#what-is-not-proved) · [Build](#build)

</div>

---

> [!IMPORTANT]
> **The link with a processor is not proved.** The "machine" is a transition rule of the model, not hardware or software.

## At a glance

| | |
|---|---|
| **What it is** | A Rocq model of remote attestation: a verifier sends a nonce, a machine measures a program, runs it and returns (nonce, measurement, output, tag) |
| **What is proved** | An accepted report implies that a program with the expected hash ran after the challenge and produced this output, under the two hypotheses below |
| **What is assumed** | An unforgeable tag and an unpredictable nonce, as explicit premises of the theorems |
| **Axioms** | None: `Print Assumptions` reports "Closed under the global context" for the 17 results listed at the end of `proofs/Temoins.v` |
| **What is missing** | Any link with a real machine, and a real MAC and hash |

## The protocol

<p align="center">
  <img alt="How the aizelin-attest protocol works: a verifier sends a nonce through an attacker, the machine measures the program, runs it and tags the report; Rocq proves that an accepted report means a program with the expected hash ran, under stated assumptions" src="docs/img/how-it-works.en.svg" width="640">
</p>

The attacker sits in the middle. It chooses the loaded program, the nonce given to the machine, and the (report, tag) handed to the verifier. The authenticated message is `domain ‖ nonce ‖ measurement ‖ length ‖ output`.

## What is proved

| Theorem | Statement |
|---|---|
| `accepted_report_ran` | an accepted report implies, in this order: the challenge, the load of some `p` with that nonce, the run of `p` producing the output, the acceptance; and `H p = H p0` |
| `accepted_report_ran_p0` | either `p0` ran, or some `p ≠ p0` with `H p = H p0` was loaded and run during the session |
| `accepted_once` | a nonce is accepted only once |
| `encode_inj` | the encoding is injective for fixed nonce and measurement widths |
| `honest_run_accepted` | an honest session is accepted and satisfies the hypotheses, so the theorems are not vacuous |

`p0` is the expected program and `H` the hash used for the measurement. The full verifier also rejects a modified output, another program and a replayed report: `modified_output_rejected`, `other_program_rejected`, `replayed_report_rejected`.

## What is assumed

These are premises of the theorems. They are never proved here.

- **`Unforgeable`**: an accepted valid tag is for a message the machine authenticated earlier.
- **`Unpredictable`**: the nonce of a challenge was not given to the machine before that challenge. A reused nonce breaks it.
- **The verifier** compares the nonce, the measurement and the tag.
- **The machine** (rules of `step`) reads a fixed-width nonce, measures at load time, runs the measured code, and emits a tag only after a run.

Collision resistance of `H` is *not* assumed. A fixed-width hash over programs of any length always has collisions, so `accepted_report_ran_p0` keeps another program with the same hash as a possible case, and names it as the one that ran in the session. That nobody can find such a program is a property of a real hash, outside this model.

## Why each check is needed

For each guarantee, `proofs/Temoins.v` proves a counterexample: remove the guarantee, and an attack goes through.

| Guarantee removed | Counterexample |
|---|---|
| nonce comparison | `no_nonce_replay` |
| unpredictable nonce | `predictable_nonce_replay` |
| unforgeable MAC | `forged_tag` |
| tag verification | `no_tag_modified_output` |
| measurement comparison | `no_meas_other_program` |
| executed code = measured code | `late_write_attack` |
| fixed nonce width on the machine side | `var_width_splice` |
| no collision | `collision_other_program` |

## What is not proved

- No link with a processor, an instruction set, a memory image or executable code. The rules of `step` are obligations still to be discharged.
- Key secrecy and its exclusive use by the run step are built into the model, not proved.
- Neither HMAC nor SHA-512 is specified or implemented: `mac` and `H` are abstract (fixed-width measurement).
- `Unforgeable` is a symbolic idealisation, with no computational bound or probability.
- One loaded program at a time, atomic run, abstract `Exec`, unbounded bytes.
- The domain prefix plays no role: the model has no other use of the key.
- Safety only: nothing about liveness, side channels, faults or physical access.

## Build

Rocq 9.2, no other dependency:

```sh
git clone https://github.com/aizelin/aizelin-attest.git
cd aizelin-attest
bash scripts/build.sh
```

| File | Content |
|---|---|
| `proofs/Protocole.v` | the model, the hypotheses and the main theorems |
| `proofs/Temoins.v` | the counterexamples, the rejections and the axiom report |

## Contributing, citing

A forgotten hypothesis, or a sentence stronger than the proof? Open an [issue](https://github.com/aizelin/aizelin-attest/issues/new/choose), in English or French. To cite this work, use [CITATION.cff](CITATION.cff).

## Related projects

Part of [Aizelin](https://github.com/aizelin/aizelin), a formally verified RISC-V computer. See also [aizelin-secure-boot](https://github.com/aizelin/aizelin-secure-boot): Ed25519, SHA-512 and ChaCha20-Poly1305 proved for RV32IM. The two are not connected by any theorem.

## License

[Apache License 2.0](LICENSE): free use, commercial included; patent grant included. See [NOTICE](NOTICE).
