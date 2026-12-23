# The mean volume in simplicial quantum gravity on an unrecognisable four-manifold is not a computable number

**Arhan Canli** (Quantavane). Preprint, version 1.0, 23 December 2026: [`paper/main.pdf`](paper/main.pdf). Not peer reviewed.

A real number is computable if one program prints it to any accuracy that is asked for. Geroch and Hartle ([1806.09237](https://arxiv.org/abs/1806.09237), 1986) asked whether expectation values in a sum over four-dimensional spacetimes are computable numbers. They warned that a recipe that no computer can follow does not settle this: the number may still be computable in another way.

The paper treats a regulated form of the sum: dynamical triangulations with the weight exp(-λ₄N₄ + λ₀N₀ - εN₄²), ε > 0, where N₄ is the number of 4-simplices, that is the volume.

**Scope first.**
- This is not a statement about nature or about quantum gravity as such. It is about certain sums over triangulations with a regulator.
- There is no continuum limit. The limit that Geroch and Hartle describe is not treated, nor are observables that depend on edge lengths.
- Nothing is said about a fixed accuracy. Every approximation is a rational number. What does not exist is one program for all accuracies.
- For the four-sphere there is an equivalence only. Whether S⁴ can be recognised by an algorithm is a major open question.
- General bounded observables, variances, and the mean total curvature at one single coupling are not treated.

## Results
All manifolds are connected. A manifold M is recognisable if an algorithm decides, for every triangulated closed manifold of the same dimension, whether it is M. All couplings are computable numbers, for instance rational.

| Sum | Partition function and mean volume |
|---|---|
| one manifold M, dimension 4 | computable if and only if M is recognisable |
| M = #n(S²×S²), n ≥ 9 | not computable |
| M = S⁴ | computable if and only if S⁴ is recognisable (open) |
| one manifold M, dimension 2, or 3 and orientable | computable for every M |
| one manifold M, dimension ≥ 5 | not computable, whatever M is, also for spheres |
| all closed 4-manifolds, each manifold once | not computable; degree of the halting problem |
| all triangulations of all simply connected closed 4-manifolds | not computable; degree of the halting problem |
| all triangulations of all closed 4-manifolds | computable |
| causal triangulations with a fixed spatial manifold (S³, or orientable) | computable |

- The lines for one manifold hold at each single computable value of the couplings, for every observable that grows with the volume, and for the probability that the volume is at most n, if this probability is not zero. In dimension four the numbers have exactly the Turing degree of the recognition problem.
- If M is not recognisable and the other couplings are computable, the coupling λ₄ that is tuned to a prescribed computable mean volume is not a computable number.
- If M is not recognisable, no program computes the mean total scalar curvature as a function of Newton's constant on any interval.
- The four-dimensional lines of the table, except the one on causal triangulations, also hold if one integrates over the edge lengths between two cutoffs, for observables that are functions of the triangulation alone (for instance N₄, which is then the number of simplices and not the volume). The statements on the tuned coupling and on the curvature are not proved for this case.

## The idea
A program can list the triangulations of M, but it never knows whether a given triangulation T that has not appeared will still come. If the sum Z of the positive weights were known to any accuracy, one could list until the missing weight is smaller than the weight of T. If T has not appeared by then, it never will. If M is not recognisable, the digits of Z would decide what no program can decide.

For the mean volume r the sum Z is not known. But the weighted sum of N₄ - r is exactly 0, and its terms are positive with finitely many exceptions. So the same argument works.

## Earlier work
- Nabutovsky and Ben-Av ([hep-lat/9208014](https://arxiv.org/abs/hep-lat/9208014)): the number of triangulations of an unrecognisable manifold with at most N simplices is not a computable function.
- Nabutovsky (2006, CRM Proc. Lecture Notes 40): for the partition function at fixed topology the non-computability is in substance his. He left averages to future research.
- Tadaki ([0801.4194](https://arxiv.org/abs/0801.4194)): the mechanism for means, for the halting programs of a universal machine.
- Van Meter ([gr-qc/0506019](https://arxiv.org/abs/gr-qc/0506019)) stated that it was open whether the sum over topologies can be computed by indirect means.
- The topology is due to Markov, Novikov, Tancer ([2310.07421](https://arxiv.org/abs/2310.07421)), Gordon, and Kegel, Li and Ren ([2609.10461](https://arxiv.org/abs/2609.10461)); the number 9 is from the last paper, a recent preprint.

As far as we know the results on mean values, the "if and only if", the sum with each manifold counted once, the tuned coupling, the curvature as a function of Newton's constant and the integrals over edge lengths are new. Our search was not complete. If you know an earlier result of this kind, please open an issue and it will be credited.

## What a reader should check
Lemma 3, steps (2) and (3) of Theorem 13, and Theorem 12. The topological theorems are quoted, not proved.

## Program
`programs/toy_check.py` (Python 3, no packages, a few seconds) runs the decision procedures of the paper on finite toy models in exact rational arithmetic, with a control that must give wrong answers, and checks the counting identities used for the curvature on triangulations of S⁴. It checks the logic on small examples; no proof depends on it.

    cd programs && ./run_and_check.sh python3 toy_check.py

## Checked by Lean: the abstract lemmas only
The folder `lean` contains the recursion-theoretic part in Lean 4 with Mathlib, with only the three standard axioms. **It says nothing about manifolds.** That a manifold cannot be recognised enters as a hypothesis ("this listed set is not decidable"), and so do the convergence of the sums and the list itself.

| Statement in the paper | Lean name |
|---|---|
| Lemma 3, for computable v and computable sum | `QGComp.core` |
| Theorem 6(a), hard direction, abstract form | `QGComp.partition_function` |
| Theorem 6(b), hard direction, abstract form, for an observable above (below) its mean with finitely many exceptions | `QGComp.mean_not_computable`, `mean_not_computable'` |
| Theorem 13, that W is not computable, abstract form | `QGComp.once_not_computable`, with `reps_decide` |
| Theorem 16, abstract form: a sum over all indices with a computable tail bound | `QGComp.total_computable` |

Not in Lean: Lemmas 1 and 2, the other directions, Turing degrees, the mean value in Theorem 13, Corollary 9, Theorems 12, 15, 18 and 19, and all topology. `lean/Statements.lean` prints the statements and their axioms.

## Use of AI
Artificial intelligence was used for assistance. The author takes responsibility for the content.

## Licence
Copyright (c) 2026 Arhan Canli (Quantavane). Text: CC BY 4.0 (`LICENSE`). Programs: MIT (`LICENSE-CODE`).
