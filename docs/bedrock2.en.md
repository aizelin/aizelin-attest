# Report code: bedrock2 and RV32IM

[Français](bedrock2.md) · [README](../README.md)

The code of `bedrock2/` computes the digest of an image and the tag of a report, then wipes its scratch areas. Its proofs are about the bedrock2 source semantics and the RV32IM machine of riscv-coq, not about a real processor. [Summary table](../README.md#report-code-in-bedrock2-and-rv32im).

## HMAC-SHA-512 in bedrock2

`hmac_sha512(key, klen, buf, len, ob, out, kp, ws)` ([`HmacCode.v`](../bedrock2/HmacCode.v)) calls the already proved bedrock2 `sha512` of aizelin-secure-boot twice. `buf`: 128 free bytes then the message; `ob`: 192 scratch bytes; `kp`: constants K (640 bytes, read); `ws`: 1024 scratch bytes; `out`: 64 bytes.

| Theorem | Statement |
|---|---|
| `hmac_ok` | if `klen ≤ 128`, `128 + len < 2^32`, `kp` holds K, the lengths above are met and the areas are pairwise disjoint: the call terminates, `out` holds `hmac_sha512 key message` (`proofs/Hmac.v`), key, message and K are unchanged, so is memory outside the listed areas, the I/O trace is unchanged. Callee hypotheses: contracts of `xpad_step` and `sha512` (`spec_of_sha512_len`) |
| `hmac_closed` | the same contract on the concrete function table, with no callee hypothesis |
| `hmac_witness` | on a concrete memory (RFC 4231, case 1), the call terminates and writes the RFC tag, distinct from the one obtained by swapping the two pads |

Build: `SB=<aizelin-secure-boot> B=<built bedrock2, compiler included> bedrock2/build.sh`. `python3` is also required. Tested revisions: [aizelin-secure-boot](https://github.com/aizelin/aizelin-secure-boot) `313ba42`; bedrock2 `f3d6551` built by its `scripts/build-field.sh` (`B` is then `$WORK/fiat/rupicola/bedrock2`), with the bedrock2 patches 0001 to 0009 and the riscv-coq patches of [aizelin](https://github.com/aizelin/aizelin/tree/main/patches). `SB` must contain `spec_of_sha512_len` and `scripts/rocq-guard.py`; it is read, never modified. The script requires "Closed under the global context" and checks that broken programs (for HMAC: swapped pads, inner hash length, key padding) make the proof fail.

Limits: proof on the bedrock2 source semantics (machine code: see below); no connection to the kernel. Keys longer than 128 bytes are not handled. Constant time is not proved. `hmac_sha512` alone erases nothing: `buf`, `ob` and `ws` keep key-derived values on return (see wiping below).

## Attestation report in bedrock2

`attest_report(d, buf, ob, out, kp, ws)` ([`ReportCode.v`](../bedrock2/ReportCode.v)) reads a nine-word descriptor (key, domain, nonce, 64-byte digest, output, and their lengths), writes the message of `Encodage.v` at `buf + 128`, calls `hmac_sha512` and returns the message length.

- `report_ok` ([`ReportMain.v`](../bedrock2/ReportMain.v)): the buffer holds `Encodage.message`, `out` holds `Encodage.HMAC` of the key over that message; the inputs are unchanged. `report_closed` ([`ReportClosed.v`](../bedrock2/ReportClosed.v)): the same contract on the function table, with no callee hypothesis.
- `report_model`: for a nonce of the model's width, the buffer holds the model's encoding of the report and the written tag is its MAC.
- `report_ok` fixes no nonce width and the code checks none. Messages signed with another width are covered at model level by `attest_ran_or_forgery_largeurs`, as messages authenticated outside the model steps; no theorem composes this result with the execution of the code.
- Premises: disjoint memory areas of the expected sizes, SHA-512 constants K present at `kp`, message shorter than 2^32 - 128 bytes.
- Witnesses: `report_run` (concrete memory, fields of any length under 2^30 in total), `report_witness` (values of `Instance.Exemple`, tag also obtained with Python's `hmac` module, different from the tag of the encoding without lengths), `report_edges` (empty domain, nonce and output).
- Negative controls in `build.sh`: nonce and digest swapped, output length omitted or wrong, wrong total length, wrong descriptor offset.

Not covered: erasure of `buf`, `ob` and `ws` by `attest_report` alone (see the next section); constant time; computation of the digest (supplied by the caller: any 64 bytes, nothing proves it is the SHA-512 of the image); nonce freshness and execution (model only); keys longer than 128 bytes; security of HMAC.

## Wiping the scratch areas

`attest_report_wiped(d, buf, ob, out, kp, ws)` ([`WipeCode.v`](../bedrock2/WipeCode.v)) calls `attest_report`, then zeroes `buf` (128 bytes + message), `ob` (192 bytes) and `ws` (1024 bytes).

- `attest_report_wiped_ok` ([`WipeMain.v`](../bedrock2/WipeMain.v)), same premises as `report_ok`: same returned length, `out` holds the same `Encodage.HMAC`, `buf`, `ob` and `ws` contain only zeros; descriptor, inputs, `kp` and the rest of memory are unchanged. `attest_report_wiped_closed` ([`WipeClosed.v`](../bedrock2/WipeClosed.v)): no callee hypotheses.
- Witness `wiped_witness`: concrete memory, `buf`, `ob` and `ws` non-zero before the call. Mutants: wiped length too short, `ws` forgotten, `ob` forgotten.
- `kp` holds the public SHA-512 constants and `out` the returned tag: they are not wiped.
- Limit: the proof covers the memory of those areas, in the source semantics. Registers and the stack of the compiled code (`sha512` locals included) are neither wiped nor covered.

## RV32IM machine code of `attest_report_wiped`

[`WipeSize.v`](../bedrock2/WipeSize.v): the verified bedrock2 compiler compiles `attest_report_wiped` and its callees into 1630 instructions (6520 bytes), required stack 128 words (512 bytes).

`attest_report_wiped_riscv` ([`WipeRiscv.v`](../bedrock2/WipeRiscv.v)), through `compiler_correct_wp`: on the RV32IM machine of riscv-coq, running this image reaches the return address, with the message length in `a0`, the tag in `out`, zeros in `buf`, `ob` and `ws`, inputs, `kp` and the rest of the data unchanged, and no input-output.

Hypotheses (premises):
- those of `report_ok` on the data (sizes, disjointness, `klen ≤ 128`, constants K at `kp`);
- image loaded at `p_funcs`, executable, disjoint from data and stack; at least 128 words of stack, `sp` at the top of the stack;
- `pc` on the function (offset 5772), arguments in the argument registers, `ra` aligned to 4;
- the rest of bedrock2's `machine_ok` (initialised registers, no memory on MMIO addresses).

Axioms: propositional and functional extensionality.

Witness [`WipeRiscvWitness.v`](../bedrock2/WipeRiscvWitness.v): `riscv_non_vide` states that there is a machine state that meets the machine premises (`machine_ok`: code image at 0x100000, 128-word stack at 0x200000, `sp` at the top; `pc` on the function, `ra` = 0x300000, arguments in the call registers), with `buf`, `ob` and `ws` nonzero, whose execution reaches 0x300000 with a memory `mH'` satisfying `machine_ok` on the final state, in which these three areas are zero and `out` holds the example tag. Two faulty cases are rejected: a stack one word too short (`short_stack_refused`), no code byte at the load address (`no_code_refused`).

Not covered: the witness exhibits one state, built by hand in the model; the riscv-coq model is not the project's processor and no boot code loads the image; caller-saved registers and the stack are not wiped and may keep key-derived values; constant time.

## Measured attestation in bedrock2

`attest_measured(d, buf, ob, out, kp, ws)` ([`MeasureCode.v`](../bedrock2/MeasureCode.v)) reads an eleven-word descriptor (the nine of `attest_report`, then the address and length of the image), writes SHA-512 of the image to the descriptor's digest area with the proved `sha512`, then calls `attest_report`. The image is only read.

- `measured_ok` ([`MeasureMain.v`](../bedrock2/MeasureMain.v)): the digest area receives `Encodage.SHA512` of the image present in memory, whatever its initial content; message and tag carry that digest; the image is unchanged. `measured_closed` ([`MeasureClosed.v`](../bedrock2/MeasureClosed.v)): no callee hypothesis.
- `measured_model`: the signed report is `Report nonce (H image) output` of the `attest` instance, `image` being the one in memory.
- Premises: those of the report, with the image area among the pairwise disjoint areas; a descriptor whose lengths are exact; a key of at most 128 bytes; a 1024-byte `ws`.
- Witnesses: `measured_witness` ("programme": the tag of `report_witness`; "programmf": another digest, another tag; computed on these two images, not a general statement), `measured_edges` (empty image).
- Negative controls in `build.sh`: wrong image length or address, digest not recomputed.

Limit: the proof says the digest is that of the area named by the descriptor, not that this area is the code the processor executes (the kernel's role). `attest_measured` alone wipes nothing and has no machine-code theorem (see the next section); constant time is not covered.

## Combined attestation: measure, sign, wipe

`attest_measured_wiped(d, buf, ob, out, kp, ws)` ([`FullCode.v`](../bedrock2/FullCode.v)) calls `attest_measured`, then zeroes `buf` (128 bytes + message), `ob` (192 bytes) and `ws` (1024 bytes). `sha512` works on the image inside `ws` (words, states, padding block): wiping `ws` covers these areas.

- `attest_measured_wiped_ok` ([`FullMain.v`](../bedrock2/FullMain.v)): the digest area receives `Encodage.SHA512` of the image, `out` holds `Encodage.HMAC` of the key over the message carrying that digest, `buf`, `ob` and `ws` hold only zeros; descriptor, key, image, inputs, `kp` and the rest of memory are unchanged. `attest_measured_wiped_closed` ([`FullClosed.v`](../bedrock2/FullClosed.v)): no callee hypothesis.
- [`FullSize.v`](../bedrock2/FullSize.v): 1709 RV32IM instructions (6836 bytes), required stack 149 words (596 bytes).
- `attest_measured_wiped_riscv` ([`FullRiscv.v`](../bedrock2/FullRiscv.v)): on the riscv-coq RV32IM machine, running this code reaches the return address with the same guarantees, the message length in `a0` and no input or output.
- Machine witness [`FullRiscvWitness.v`](../bedrock2/FullRiscvWitness.v): `full_riscv_non_vide` states that there is a machine state that meets the machine premises (`machine_ok`: code image at 0x100000, 149-word stack at 0x200000, `sp` at the top; `pc` on the function, `ra` = 0x300000, arguments in the call registers), with `buf`, `ob` and `ws` nonzero and the image to measure in place, whose execution reaches 0x300000 with a memory `mH'` satisfying `machine_ok` on the final state, in which these three areas are zero, the image is intact and `out` holds the example tag. Refused faulty cases: a stack one word short, no code byte at the load address.
- Witness `full_witness` (concrete memory, `buf`, `ob` and `ws` nonzero before the call; "programme" and "programmf" give two digests and two tags). Negative controls: `ws` not wiped, `ob` not wiped, `buf` wipe too short, call to `attest_measured` omitted.

Premises:
- an eleven-word descriptor, pairwise disjoint areas (image and key included), exact descriptor lengths, a key of at most 128 bytes;
- `buf` of 128 bytes + message, with 128 + message < 2^32; `ob` 192 bytes, `out` 64, `ws` 1024, digest area 64; the SHA-512 K constants at `kp`;
- machine code: code image loaded at `p_funcs`, executable, disjoint from data and stack; at least 149 words of stack, `sp` at the top of the stack; `pc` at offset 6180, arguments in the call registers, `ra` 4-aligned; the rest of `machine_ok`.

Axioms: none for the source contract; propositional and functional extensionality for the machine code.

Not covered:
- `attest_measured_wiped` alone wipes neither the stack nor the registers (see the next section); `kp` and `out` are not wiped;
- nonce freshness: the program signs the nonce it receives without checking it;
- the signed output is supplied by the caller: nothing proves it comes from running the measured image;
- keys longer than 128 bytes (see "Keys of any length");
- the security of HMAC and SHA-512 is assumed, not proved;
- the machine witness of this section shows a single state, built by hand in the model;
- the riscv-coq model is not the project's processor; no boot code loads the code; the digest is that of the area named by the descriptor, not necessarily of the executed code;
- constant time; the link to the `attest` model is stated for `attest_measured` (`measured_model`) only.

## Wiping the stack and registers

[`CleanCode.v`](../bedrock2/CleanCode.v): a 170-instruction RV32IM wrapper, written by hand and placed right after the `attest_measured_wiped` image (entry at offset 6836). It saves `ra`, calls the function, reloads `ra`, writes zero to the 150 words below `sp`, zeroes the caller-saved registers other than `ra` and `a0` (`t0`-`t6`, `a1`-`a7`), then returns. The compiler and the earlier statements are unchanged.

`attest_clean_riscv` ([`CleanRiscv.v`](../bedrock2/CleanRiscv.v)): on the riscv-coq RV32IM machine, running from the wrapper entry reaches the return address with:
- the guarantees of `attest_measured_wiped_riscv` on the data, and no input or output;
- the 600 stack bytes zero;
- `a0` = message length, `ra` and `sp` returned to the caller, the other caller-saved registers zero, the callee-saved registers at their entry values.

Premises: those of `attest_measured_wiped_riscv`, with the image and the wrapper loaded at `p_funcs`, `pc` at offset 6836 and a stack of exactly 600 bytes below `sp` (the rest of the caller's stack is part of the frame `Rdata`, hence unchanged). The leakage trace is not in the conclusion.

Axioms: propositional and functional extensionality.

Witness [`CleanRiscvWitness.v`](../bedrock2/CleanRiscvWitness.v): `clean_riscv_non_vide` states that there is a state that meets the machine premises, with the stack at 0xaa and nonzero working registers, whose execution reaches 0x300000 with the stack and working registers zero. Faulty case: with no code byte at the load address, `machine_ok` is refuted (`clean_no_code_refused`). `clean_short_stack_refused` only says that a stack one word short does not meet the size premise; it studies no execution. Negative controls in `build.sh`: the proof no longer goes through if a register is not wiped, if a stack word is not wiped or if stack wiping is omitted; for the stack, it fails as soon as the wrapper's code is read.

Not covered: CSRs and internal state of a real processor (caches, buffers, pipeline); an interrupt that copies the registers elsewhere; a stop before the end; `kp` (public constants) and `out` (the tag), not wiped; the leakage trace; the key itself, which the caller keeps; constant time. The riscv-coq model is not the project's processor.

## Keys of any length

`attest_any_key(d, buf, ob, out, kp, ws, hk)` ([`AnyKeyCode.v`](../bedrock2/AnyKeyCode.v)) replaces, for the duration of the call, a key longer than 128 bytes with its SHA-512, stored in `hk` (64 bytes), as the HMAC standard requires, calls `attest_measured_wiped`, restores the descriptor and zeroes `hk`.

- `attest_any_key_ok` ([`AnyKeyMain.v`](../bedrock2/AnyKeyMain.v)): the guarantees of `attest_measured_wiped`, without the 128-byte bound; `out` holds `Encodage.HMAC` of the given key; descriptor and key unchanged; `hk` holds only zeros on return. `attest_any_key_closed` ([`AnyKeyClosed.v`](../bedrock2/AnyKeyClosed.v)): no callee hypothesis.
- [`AnyKeySize.v`](../bedrock2/AnyKeySize.v): 1800 RV32IM instructions (7200 bytes), required stack 170 words (680 bytes).
- `attest_any_key_riscv` ([`AnyKeyRiscv.v`](../bedrock2/AnyKeyRiscv.v)): the same guarantees on the riscv-coq RV32IM machine. Witness `any_riscv_non_vide` ([`AnyKeyRiscvWitness.v`](../bedrock2/AnyKeyRiscvWitness.v)): 131-byte key; refused faulty cases: a stack one word short, no code byte.
- Witness `any_key_witness`: keys of 32 bytes (00 to 1f) and of 128, 129 and 131 bytes (0xaa; 131: the length of RFC 4231 case 6), nonzero scratch areas. Truncating the 129 and 131-byte keys to 128 bytes changes the tag. Negative controls: threshold at 200, 129 or 127, length not replaced by 64, `hk` not wiped, key address or key length not restored in the descriptor.

Premises: those of `attest_measured_wiped` without the key bound, plus 64 bytes `hk` disjoint from the other areas. The key length fits in a word (less than 2^32 bytes), the only bound of the `sha512` contract. Axioms: none for the source contract; propositional and functional extensionality for the machine code.

Not covered: `attest_any_key` alone wipes neither the stack nor the registers (the first `sha512` works on the key; see the next section); constant time (the duration depends on the key length); the other limits of `attest_measured_wiped`.

## Wiping the stack and registers, keys of any length

[`AnyCleanCode.v`](../bedrock2/AnyCleanCode.v): the same wrapper around `attest_any_key`: 191 instructions, placed after the image (entry at offset 7200), 171 stack words zeroed (the compiled code's stack and the `ra` word), the same registers zeroed.

`attest_any_key_clean_riscv` ([`AnyCleanRiscv.v`](../bedrock2/AnyCleanRiscv.v)): the conclusions of `attest_clean_riscv`, without the 128-byte key bound, with `hk` zeroed and 684 bytes of stack zeroed. Premises: those of `attest_any_key_riscv`, with image and wrapper loaded at `p_funcs`, `pc` at offset 7200 and a stack of exactly 684 bytes below `sp`. Axioms: propositional and functional extensionality.

Witness [`AnyCleanRiscvWitness.v`](../bedrock2/AnyCleanRiscvWitness.v): two initial states with a 131-byte key in memory, pointed to by the descriptor, a stack at 0xaa and nonzero scratch registers. `any_clean_riscv_non_vide`: memory holds only the code, the stack and the areas of the call. `any_clean_riscv_cadre_non_vide`: it also holds 64 bytes of caller data (`Rdata`) and a `jal 0, 0` loop at the return address (`Rexec`), still present at the end. Faulty case: no code byte (`any_clean_no_code_refused`). `any_clean_short_stack_refused` only says that a stack one word short does not meet the size premise. Negative controls of `build.sh`: one register not wiped, one stack word not wiped, stack wipe omitted; the proof fails as soon as it reads the wrapper code, before the theorem. Limits of the witnesses: the frame `R` is empty in both, and the execution of the loop after the return is not shown.

Not covered: CSRs and internal state of a real processor (caches, buffers, pipeline); an interrupt copying registers or stack elsewhere; a stop before the end; `kp` and `out`, not wiped; the leakage trace; the key, kept by the caller; constant time (the duration depends on the key length); stack beyond the 684 bytes is not wiped; the witnesses show only two states. The riscv-coq model is not the project's processor and no boot loads the code.
