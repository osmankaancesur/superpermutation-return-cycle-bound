# Return-cycle lower bound for multiples of three

The theorem `AlmanacSubmission.uniform_return_lower` applies to every covering word over 3m+3 symbols for each integer m ≥ 4. The companion manuscript states the formula in Theorem 1. Its strict comparison to Almanac bounds 34, 55 and 65 is a separate mathematical argument. The stronger fixed-size result on 15 symbols has its own project and submission.

## Build

Use Lean 4.35.0 and the committed Lake manifest, with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run `lake build AlmanacSolution` at this root. Check `#print axioms AlmanacSubmission.uniform_return_lower` after importing `AlmanacSolution`. The three expected axioms are propext, Classical.choice and Quot.sound. The Statement and Challenge files are scaffold placeholders replaced by the Almanac. The word theorem is in AlmanacSolution.

## Sources

Osman Kaan Cesur directed this AI-assisted project. OpenAI agents developed the new return argument, wrote the Lean modules ArdicCredit, ArdicGeometry and ArdicWord and the submission wrapper, and assisted with checking and writing. The geometry and transfer build on Jay Pantone, Jaehun Jung and Bruno Bucciotti. The inherited modules are unchanged from [Bucciotti's checked tree](https://github.com/Whov/Haruhi_problem/tree/d02b43bac4d60f4e546e176a00d728bef137ea7a).

The upstream NOTICE describes Bucciotti's development. Keep LICENSE, NOTICE and licenses/ intact. The full upstream inventory referred to in NOTICE is retained as `verification/upstream-source-provenance.tsv`. It includes upstream files outside this build. `verification/source-sha256.txt` records the files actually distributed here except itself. Its SHA-256 digests can be checked with `sha256sum -c verification/source-sha256.txt`. The reference to a research note in ArdicCredit is historical. Sections 2–3 of the companion paper give the complete argument for the new inequality.
