<div align="center">

# aizelin-attest

[Français](README.fr.md) · **English**

**An attestation protocol, modelled and proved in Rocq, with proved code for its report.**<br/>
If the verifier accepts a report, a program with the expected hash really ran, provided the tag cannot be forged and the nonce cannot be guessed.

[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)
![Rocq 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![Scope: model and report code](https://img.shields.io/badge/scope-model%20%2B%20report%20code-283272)

[At a glance](#at-a-glance) · [Protocol](#the-protocol) · [Theorems](#what-is-proved) · [Hypotheses](#what-is-assumed) · [Necessity](#why-each-check-is-needed) · [Limits](#what-is-not-proved) · [Build](#build)

</div>

---

> [!IMPORTANT]
> **The link with a processor is not proved.** The "machine" of the protocol is a transition rule of the model, not hardware or software. The code in `bedrock2/` computes the measurement and the tag; no theorem says that the measured image is the code being executed, or that the signed output comes from running it.

## At a glance

| | |
|---|---|
| **What it is** | A Rocq model of remote attestation: a verifier sends a nonce, a machine measures a program, runs it and returns (nonce, measurement, output, tag). With it, bedrock2 code that measures an image, writes the report, tags it with HMAC-SHA-512 and wipes its scratch areas |
| **What is proved** | In the model, an accepted report implies that a program with the expected hash ran after the challenge and produced this output, under the two hypotheses below. The code computes the specified digest and tag, down to the RV32IM instructions |
| **What is assumed** | An unforgeable tag and an unpredictable nonce, as explicit premises of the theorems |
| **Axioms** | None for the model, the HMAC-SHA-512 instance and the contracts of the bedrock2 source. Propositional and functional extensionality for the theorems on the RV32IM code |
| **What is missing** | Any link with a real processor, and any proof that HMAC-SHA-512 is secure |

## The protocol

<p align="center">
  <img alt="How the aizelin-attest protocol works: a verifier sends a nonce through an attacker, the machine measures the program, runs it and tags the report; Rocq proves that an accepted report means a program with the expected hash ran, under stated assumptions" src="docs/img/how-it-works.en.svg" width="640">
</p>

The attacker sits in the middle. It chooses the loaded program, the nonce given to the machine, and the (report, tag) handed to the verifier. The authenticated message is `domain ‖ nonce ‖ measurement ‖ length ‖ output`, in bytes.

## What is proved

### The protocol model

| Theorem | Statement |
|---|---|
| `accepted_report_ran` | under `Unforgeable` and `Unpredictable`, an accepted report implies, in this order: the challenge, the load of some `p` with that nonce, the run of `p` producing the output, the acceptance; and `H p = H p0` |
| `accepted_report_ran_p0` | under the same hypotheses, either `p0` ran, or some `p ≠ p0` with `H p = H p0` was loaded and run during the session |
| `accepted_ran_or_forgery` | under `Unpredictable` only, with no hypothesis on the MAC: a forgery (valid tag on a message the machine had not authenticated), or some `p ≠ p0` with `H p = H p0` ran during the session, or `p0` ran |
| `accepted_once` | under `Unforgeable` and `Unpredictable`, a nonce is accepted only once |
| `encode_inj` | the encoding is injective for fixed nonce and measurement widths |
| `honest_run_accepted` | an honest session is accepted and satisfies the hypotheses, so the theorems are not vacuous |

`p0` is the expected program and `H` the hash used for the measurement. "During the session" means after the challenge and before an acceptance consumes its nonce. The full verifier also rejects a modified output, another program and a replayed report: `modified_output_rejected`, `other_program_rejected`, `replayed_report_rejected`.

### HMAC-SHA-512 and the concrete message

The instance `attest` takes `H` = SHA-512 of the program image and `mac` = HMAC-SHA-512. Its message carries every length, on 8 bytes: `len8(dom) ‖ dom ‖ len8(nonce) ‖ len8(measurement) ‖ nonce ‖ measurement ‖ len8(output) ‖ output`.

| Theorem | Statement |
|---|---|
| `rfc4231_1` to `rfc4231_7` | the seven HMAC-SHA-512 vectors of RFC 4231, computed in Rocq |
| `message_inj` | the encoding is injective, with free widths (domain, nonce and measurement shorter than 2^64 bytes) |
| `domain_separation` | two distinct domains never give the same message |
| `nolen_collision` | without the lengths, two distinct domains give the same message and the same tag |
| `attest_ran_or_forgery` | under `Unpredictable`, with a key also used for messages `len8(dom') ‖ dom' ‖ …`, `dom' ≠ dom` (domains shorter than 2^64 bytes), an accepted report implies: a forgery of HMAC-SHA-512 (message authenticated nowhere), or another image with the same SHA-512 digest ran during the session, or the expected image ran |
| `attest_ran_or_forgery_largeurs` | the same conclusion when the key may also have authenticated messages of the same domain whose nonce width differs from the model's (`AutreLargeur`), for a model width below 2^64 bytes; its premises are met by `Exemple.other_width_premises` |
| `same_domain_reuse` | if another use of the key has the same domain, a report is accepted with no run, its message being authenticated by that use: the conclusion of `attest_ran_or_forgery` is then false |
| `attest_honest` | an honest session is accepted and satisfies `Unforgeable` and `Unpredictable` |

### Report code in bedrock2 and RV32IM

Each function has a contract with no callee hypothesis: the call terminates, writes the specified bytes and leaves memory outside its output and scratch areas unchanged. The RV32IM theorems are about the binary produced by bedrock2's verified compiler, on the machine of riscv-coq; to zero the stack and registers, a short hand-written wrapper is added, and proved with it.

| Function | What it does | Source contract | RV32IM theorem |
|---|---|---|---|
| `hmac_sha512` | HMAC-SHA-512, key of at most 128 bytes | `hmac_closed` | none |
| `attest_report` | writes the message and its tag, with a digest supplied by the caller | `report_closed` | none |
| `attest_report_wiped` | the same, then zeroes the scratch areas | `attest_report_wiped_closed` | `attest_report_wiped_riscv` |
| `attest_measured` | computes the SHA-512 of the image, then the report | `measured_closed` | none |
| `attest_measured_wiped` | the same, then zeroes the scratch areas | `attest_measured_wiped_closed` | `attest_measured_wiped_riscv`; with stack and registers zeroed too: `attest_clean_riscv` |
| `attest_any_key` | the same for a key of any length (below 2^32 bytes) | `attest_any_key_closed` | `attest_any_key_riscv`; with stack and registers zeroed too: `attest_any_key_clean_riscv` |

- `measured_model` links the code to the model: the message and tag written by `attest_measured` are those of the `attest` instance for the image in memory, when the nonce has the model's width (the code does not check it).
- Each RV32IM theorem comes with a concrete initial state that meets its premises; without the code in memory, these premises are refuted. Broken variants of the code make the proofs fail.
- Premises (areas, stack, registers, loading), code sizes, witnesses and limits of each function: [docs/bedrock2.en.md](docs/bedrock2.en.md).

## What is assumed

These are premises of the theorems. They are never proved here.

- **`Unforgeable`**: an accepted valid tag is for a message the machine authenticated earlier. It is about one given trace and is not proved for HMAC. Quantified over all traces, it is false for every `mac` (`unforgeable_not_invariant`); with 64-byte tags, collisions exist (`hmac_collision`) and a single one is enough to break it (`collision_breaks_unforgeable`). `accepted_ran_or_forgery` and `attest_ran_or_forgery` do without it.
- **`Unpredictable`**: the nonce of a challenge was not given to the machine before that challenge. A reused nonce breaks it.
- **The verifier** compares the nonce, the measurement and the tag.
- **The machine** (rules of `step`) reads a fixed-width nonce, measures at load time, runs the measured code, and emits a tag only after a run. The fixed width is needed with the encoding that carries no nonce length (`var_width_splice`); with the concrete message, `attest_ran_or_forgery_largeurs` admits signatures of other widths.

Collision resistance of `H` is *not* assumed. A fixed-width hash over programs of any length always has collisions, so `accepted_report_ran_p0` keeps another program with the same hash as a possible case, and names it as the one that ran in the session. That nobody can find such a program is a property expected of SHA-512, not proved here.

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

- No link between the model's machine and a processor. The rules of `step` are obligations still to be discharged. The riscv-coq machine is not the Aizelin processor, and no boot code loads the report code.
- The report code signs the nonce and the output it receives: freshness of the nonce and origin of the output exist in the model only. The digest is that of the area named by the caller, not necessarily of the executed code.
- Key secrecy and its exclusive use by the run step are built into the model, not proved. In the `attest` instance, the other uses of the key are a list of messages, not steps of the model; that they carry another domain with the same framing (`Foreign`) is a premise, and another domain without this framing is not enough.
- The security of HMAC-SHA-512 and SHA-512: no computational bound or probability. Forgery and collision remain branches of the conclusion.
- Constant time is not proved, and the duration of `attest_any_key` depends on the key length.
- One loaded program at a time, atomic run, abstract `Exec`.
- Safety only: nothing about liveness of the protocol, side channels, faults or physical access.

## Build

Model, instance and counterexamples, with Rocq 9.2, its standard library and `python3`:

```sh
git clone https://github.com/aizelin/aizelin-attest.git
cd aizelin-attest
bash scripts/build.sh
```

The script requires "Closed under the global context" for the 48 results it checks.

The code of `bedrock2/` has its own script, which needs [aizelin-secure-boot](https://github.com/aizelin/aizelin-secure-boot) and a built bedrock2 with its compiler ([tested revisions](docs/bedrock2.en.md#hmac-sha-512-in-bedrock2)):

```sh
SB=<aizelin-secure-boot> B=<built bedrock2> bash bedrock2/build.sh
```

| Path | Content |
|---|---|
| `proofs/Protocole.v` | the model, the hypotheses and the main theorems |
| `proofs/Temoins.v` | the counterexamples and the rejections |
| `proofs/Hmac.v`, `TestHmac.v` | HMAC-SHA-512 and the RFC 4231 vectors |
| `proofs/Encodage.v`, `Instance.v` | the concrete message and the `attest` instance |
| `spec/` | SHA-512, from aizelin-secure-boot |
| `bedrock2/` | the report code, its proofs and witnesses |

## Contributing, citing

A forgotten hypothesis, or a sentence stronger than the proof? Open an [issue](https://github.com/aizelin/aizelin-attest/issues/new/choose), in English or French. To cite this work, use [CITATION.cff](CITATION.cff).

## Related projects

Part of [Aizelin](https://github.com/aizelin/aizelin), a RISC-V computer with formal proofs (scope and open gaps in its README). The report code calls the SHA-512 proved in [aizelin-secure-boot](https://github.com/aizelin/aizelin-secure-boot), which also proves Ed25519 and ChaCha20-Poly1305 for RV32IM.

## License

[Apache License 2.0](LICENSE): free use, commercial included; patent grant included. See [NOTICE](NOTICE). `spec/Sha512.v` and `spec/Hex.v` come from aizelin-secure-boot (The Aizelin authors, Apache-2.0, [`spec/LICENSE`](spec/LICENSE)), with the code unchanged; one comment in `Hex.v` is corrected.
