# Maximal CP Rank of Near-Full Complex 3-Tensors (m x n x (mn - u))

## Overview & Original Problem
For positive integers $m, n, p$, the maximal CP rank $\operatorname{mrank}_{\mathbb{C}}(m, n, p)$ of complex $m \times n \times p$ tensors is the maximum of `Holor.cprank T` over all $T \in \mathbb{C}^{m \times n \times p}$. When the third dimension is close to the full matrix-space dimension $mn$—specifically $p = mn - u$ with $3 \le m \le n$ and $u \le \min(4, m)$—a classic theorem of Atkinson–Stephens (1979), Atkinson–Lloyd (1983), and Bshouty (1990) (surveyed in Sumi–Miyazaki–Sakata 2010 and Bruzda–Friedland–Życzkowski 2024, eq. (4.24)) determines the exact maximal rank:
$$\operatorname{mrank}_{\mathbb{C}}(m, n, mn - u) = mn - \lceil u / 2 \rceil.$$

This repository contains a complete, self-contained Lean 4 formalization of `Arxiv.«0805.3777».isMaxRank_of_le_min`, verified with zero `sorry`s and only the three standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalized Statement(s)
Target declaration adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/02b08aaf84a4bd2c0c808961c36ff5af7d31f63d/FormalConjectures/Arxiv/0805.3777/TensorRank.lean) (commit `02b08aaf84a4bd2c0c808961c36ff5af7d31f63d`):
- `Arxiv.«0805.3777».isMaxRank_of_le_min`

- **Scope**: Full proof of `Arxiv.«0805.3777».isMaxRank_of_le_min` (both matching upper and lower bounds for all $3 \le m \le n$ and $u \le \min(4, m)$).
- **Conditionality**: Unconditional.

## Mathematical Sources & Existing Formalizations
- **Original Proofs & Surveys**:
  - M. D. Atkinson & N. M. Stephens, *On the maximal multiplicative complexity of a family of bilinear forms*, Linear Algebra Appl. 27 (1979), 1–8 ([DOI: 10.1016/0024-3795(79)90026-0](https://doi.org/10.1016/0024-3795(79)90026-0)).
  - M. D. Atkinson & S. Lloyd, *The ranks of $m \times n \times (mn - 2)$ tensors*, SIAM J. Comput. 12 (1983), 611–615.
  - N. H. Bshouty, *Maximal rank of $m \times n \times (mn - k)$ tensors*, SIAM J. Comput. 19 (1990), 467–471 ([DOI: 10.1137/0219031](https://epubs.siam.org/doi/10.1137/0219031)).
  - T. Sumi, M. Miyazaki & T. Sakata, *About the maximal rank of 3-tensors over the real and the complex number field*, Ann. Inst. Statist. Math. 62 (2010), 807–822 ([arXiv:0806.4048](https://arxiv.org/pdf/0806.4048)).
  - W. Bruzda, S. Friedland & K. Życzkowski, *Rank of a tensor and quantum entanglement*, Linear Multilinear Algebra 72 (2024), 1796–1859 ([arXiv:1912.06854](https://arxiv.org/pdf/1912.06854)), eq. (4.24).
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/Arxiv/0805.3777/TensorRank.lean` (commit `02b08aaf84a4bd2c0c808961c36ff5af7d31f63d`).
- **Existing Lean Formalizations**: None known for `Arxiv.«0805.3777».isMaxRank_of_le_min` at commit `02b08aaf84a4bd2c0c808961c36ff5af7d31f63d`.

## Proof Strategy
`Solution.lean` is organized into six self-contained parts:
1. **Part 1 (Slice-Subspace Bridge)**: Equivalence between `T.cprank ≤ r` and the matrix-subspace rank predicate `HasRankLe (sliceSpan T) r`, together with invariance under left/right invertible multiplication (`mulLeftRightLin`) and transposition (`transposeLin`).
2. **Part 2 (Lower Bounds for $u \in \{0, 1, 2, 3, 4\}$)**: Bshouty's block-embedding lemma lifting small-format rank lower bounds to $m \times n \times (mn - u)$, combined with explicit algebraic obstructions in $2 \times 2$ (`obstruction_2x2`, giving $u = 2$) and $4 \times 2$ (`obstruction_4x2`, giving $u = 4$) and trivial dimension bounds ($u = 0, 1, 3$).
3. **Part 3 (Hyperplane Upper Bound for $u = 1, 2$)**: Every hyperplane in $M_{m \times n}(\mathbb{C})$ has rank at most $mn - 1$, proved via normal-form reduction (`exists_equiv_diag_ones`) and explicit rank-$1$ spanning sets (`hyperplane_hasRankLe`).
4. **Part 4 (Atkinson–Stephens Dimension Reduction)**: Column- and row-reduction step (`atkinson_stephens_col_step`, `atkinson_stephens_reduction`) reducing any codimension-$k$ subspace of $M_{m \times n}(\mathbb{C})$ ($k \le m, n$) to a codimension-$k$ subspace of $M_{k \times k}(\mathbb{C})$ with rank overhead $mn - k^2$.
5. **Part 5 (Base Case $\operatorname{mrank}_{\mathbb{C}}(3, 3, 6) \le 7$)**: Orthogonal-complement pencil classification of $2$-dimensional subspaces of $M_{3 \times 3}(\mathbb{C})$ into six canonical normal forms (two rank-$1$ units, three distinct eigenvalues, Jordan $(2,1)$, Jordan $(3)$, singular chain, and singular cross), each equipped with an explicit 7-element rank-$1$ spanning set, yielding `base_3x3_six_hasRankLe_seven`.
6. **Part 6 (Main Theorem)**: Combines Parts 2–5 (applying Atkinson–Stephens reduction with $k = 3, r_0 = 7$ for both $u = 3$ and $u = 4$) to prove `isMaxRank_of_le_min`.

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao (@dumbjack) directed the project, established the research selection criteria and maintains the repository. Gemini Neon generated and refined the Lean formalization. The proof was mechanically checked using Lean 4 and Mathlib. No independent human review of the mathematical proof is claimed.

## License
Apache-2.0 (see `LICENSE`).
