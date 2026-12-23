# aizelin-attest

[Français](README.fr.md) · **English**

Rocq model of an attestation protocol: a verifier sends a nonce, a machine measures a program, runs it and returns (nonce, measurement, output, tag).

**The link with the processor is not proved.** The "machine" is a transition rule of the model, not hardware or software.

## Build

Rocq 9.2, no other dependency: `bash scripts/build.sh`

## Proved

Authenticated message: `domain ‖ nonce ‖ measurement ‖ length ‖ output`. The attacker chooses the loaded program, the nonce given to the machine and the (report, tag) handed to the verifier.

| Theorem | Statement |
|---|---|
| `encode_inj` | the encoding is injective for fixed nonce and measurement widths |
| `accepted_report_ran` | accepted report: challenge, load of some `p` with that nonce, run of `p` producing the output, acceptance, in this order; `H p = H p0` |
| `accepted_report_ran_p0` | a collision of `H` with `p0`, or `p0` ran |
| `accepted_once` | a nonce is accepted only once |
| `honest_run_accepted` | an honest session is accepted and satisfies the hypotheses |

Axioms: none (`Print Assumptions`: "Closed under the global context" for the 17 results listed at the end of `proofs/Temoins.v`).

## Theorem hypotheses (premises, never proved)

- `Unforgeable`: an accepted valid tag is for a message the machine authenticated earlier.
- `Unpredictable`: the nonce of a challenge was not given to the machine before that challenge (a reused nonce breaks it).
- Collision resistance of `H`: not assumed, the collision is a branch of the conclusion.
- Verifier: compares nonce, measurement and tag.
- Machine (rules of `step`): reads a fixed-width nonce, measures at load time, runs the measured code, emits a tag only after a run.

## Necessity (`proofs/Temoins.v`)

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

Rejection by the full verifier: `modified_output_rejected`, `other_program_rejected`, `replayed_report_rejected`.

## Not proved

- No link with a processor, an instruction set, a memory image or executable code; the rules of `step` are obligations still to be discharged.
- Key secrecy and its exclusive use by the run step are built into the model, not proved.
- Neither HMAC nor SHA-512 is specified or implemented: `mac` and `H` are abstract (fixed-width measurement).
- `Unforgeable` is a symbolic idealisation, with no computational bound or probability.
- One loaded program at a time, atomic run, abstract `Exec`, unbounded bytes.
- The domain prefix plays no role: the model has no other use of the key.
- Safety only: nothing about liveness, side channels, faults or physical access.

## License
[Apache License 2.0](LICENSE): free use, commercial included; patent grant included.
