# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic finite checks for the generalized twisted drawings paper. | Sections 1, 4, 5, 8, 9, 10 | 1 s |
| `paper/figures/make_figures.py` | Standalone figure script for the generalized twisted drawings paper. | not named in the text | 2 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| For n >= 5 let C be a five-locally twisted crossing system on K_n. If n >= 7, suppose a generalized twisted drawing in polar normal form has the crossing pairs of C up to relabeling. Then C has 2n - 3 pairwise noncrossing edges containing a Hamiltonian cycle. | Lean proof assuming a polar realization with matching crossing pairs for n ≥ 7 For n >= 7 the input includes a polar realization with the same crossing pairs up to relabeling (hReal). No realization is required at orders five and six. | none named |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib.

These files belong to the edition 2027-01-01-v5 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2027-01-01-v7 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `f1440a3b298184c6c3607d6046f8297f9992e9bc95536de1854324b37a3e94f8`; of this copy: `075c3c8f30be96c1af3874e9e71efcb488f8fbfbda7369d2a446cff7c3b961e2`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
