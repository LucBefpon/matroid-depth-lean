# Matroid depth in Lean 4

Formal proofs and executable examples accompanying *Computing contraction\*-depth with an independence oracle* by Lucas Wolff.

This supplement verifies selected results. The paper gives the full mathematical arguments. The executable optimizer in Lean uses a slower search and a coarser query bound than the main algorithm in the paper.

## Reproduce the checks

Use Python 3.10 or later and Lean 4.36.0 with its standard library and `leanchecker`. If you use Elan, install the toolchain named in [lean-toolchain](lean-toolchain) before running the checks. No Mathlib installation is needed.

From the root of a clean checkout or an unpacked source archive, run

```sh
python3 -B verify.py --jobs 2
```

The driver checks [SHA256SUMS](SHA256SUMS), builds all 125 modules in a fresh temporary directory, then runs `leanchecker --fresh -v Extension` using Lean’s standard kernel. It checks axiom dependencies for 1,162 named public theorems, prints the results for 357 selected declarations and compares 39 executable examples with [their expected output](expected-examples.txt). The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The checks run offline once the toolchain is installed. Additional files in the checkout, apart from Git metadata, will fail the inventory check. Save logs outside the checkout.

## Where to start

[Extension.lean](lean/Extension.lean) imports the five branches below. The formalization represents trees by laminar families of sets. Section 2 of the paper explains the correspondence with rooted trees.

| Branch | Formal content | Selected declarations |
| --- | --- | --- |
| [StoredRows](lean/StoredRows.lean) | Executable depth optimization, threshold decision and optimal row operations over fields with decidable equality | `Run.certified_optimum`, `Run.certified_threshold` |
| [Unseen](lean/Unseen.lean) | Relocation, exponential restriction and excluded-minor size bounds in Theorems 7.1 and 1.2 | `uniform_restriction`, `witness_exp`, `excluded_exp` |
| [Radius](lean/Radius.lean) | Residual matroids, split witnesses and local completion in Section 5 | `same_residual`, `split_seed`, `fast_iff` |
| [Coins](lean/Coins.lean) | Duality, rank measurements and the charging argument for failed tests | `opposite_dual`, `measureRows.rank`, `failure_count` |
| [Hidden](lean/Hidden.lean) | Algebraic depth separation used in Section 10 | `groups_lower`, `groups_separate` |

The examples in [lean/examples.in](lean/examples.in) exercise the executable procedures. The other branches include existence proofs. In particular, a negative threshold decision returns `none`. The proof of an excluded-minor size bound does not extract a minor.

## Limits of verification

The written proofs supply the translation between the formal encoding and trees, the faster algorithm and its sharper query bounds, excluded-minor extraction, and the running-time, field-operation and rational bit estimates. The formal depth separation supplies part of the lower-bound argument. Representability, counting and the randomized lower bounds still rely on the paper. The kernel checks the Lean statements, while correspondence with the mathematical statements requires separate review.
