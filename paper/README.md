# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | It has no description | Section 6 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| The two algorithms, membership in coNP, recognition of the split class, all three completeness conclusions and the obstruction to polynomial dependence for full output hold together under the cited theorem. | Lean proof assuming Katona and Varga on regular bipartite graphs Katona and Varga, published Theorem 10 (preprint Theorem 1.12) at degree six. Recognizing one-tough regular bipartite graphs of degree six is coNP-complete. | none named |
| Preservation on chordal inputs is coNP-complete. | Lean proof assuming Katona and Varga on regular bipartite graphs Katona and Varga, published Theorem 10 (preprint Theorem 1.12) at degree six. Recognizing one-tough regular bipartite graphs of degree six is coNP-complete. | none named |
| The language requiring both membership in the specified split class and preservation is coNP-complete. | Lean proof assuming Katona and Varga on regular bipartite graphs Katona and Varga, published Theorem 10 (preprint Theorem 1.12) at degree six. Recognizing one-tough regular bipartite graphs of degree six is coNP-complete. | none named |
| Preservation with instances confined to that split class is coNP-complete. | Lean proof assuming Katona and Varga on regular bipartite graphs Katona and Varga, published Theorem 10 (preprint Theorem 1.12) at degree six. Recognizing one-tough regular bipartite graphs of degree six is coNP-complete. | none named |
| If P differs from coNP, no algorithm computes all outputs on pairs admitting such a clique in time polynomial in deletion count and graph order. | Lean proof assuming Katona and Varga on regular bipartite graphs Katona and Varga, published Theorem 10 (preprint Theorem 1.12) at degree six. Recognizing one-tough regular bipartite graphs of degree six is coNP-complete. | none named |
| If P differs from coNP, even the equality bit on promised triples cannot be computed in time polynomial in deletion count and graph order. | Lean proof assuming Katona and Varga on regular bipartite graphs Katona and Varga, published Theorem 10 (preprint Theorem 1.12) at degree six. Recognizing one-tough regular bipartite graphs of degree six is coNP-complete. | none named |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.

These files belong to the edition 2026-12-31-v2 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v4 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `38d9d721839f668c0717f1ef3208caa90761dbd6a89daf1c3bb9656f091cc71d`; of this copy: `e66afbb67072e58fa4aa95af9c1ae8f5722506435c71031809e533f73a50378b`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
