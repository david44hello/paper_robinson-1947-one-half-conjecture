# Robinson's (1947) one-half conjecture is true

Lean 4 formalization of the main theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.23953159](https://doi.org/10.5281/zenodo.23953159)).

Let $`\mathcal S`$ be the class of injective holomorphic functions $`f(z)=z+a_2z^2+\cdots`$ on the unit disc. In 1947 R. M. Robinson asked for the largest $`r`$ such that $`\Gamma f=\frac12(f+zf')`$ is injective on $`|z|<r`$ for every $`f\in\mathcal S`$, and conjectured that it is $`\frac12`$. Barnard proved $`0.49`$ in 1978. The paper proves the conjecture.

## What is compared

[`lean/RegistryChallenge.lean`](lean/RegistryChallenge.lean) has the definitions and six theorems. It imports Mathlib only. All of them are about every $`f\in\mathcal S`$, except the sharpness. The library in `lean/Robinson/` proves them, and [`lean/RegistrySolution.lean`](lean/RegistrySolution.lean) collects them. Here $`Q_f(z,w)=1+\frac{zf'(z)-wf'(w)}{f(z)-f(w)}`$ and $`z_\theta=\frac12e^{i\theta/2}`$.

| Paper | Lean | Result | Hypotheses |
| --- | --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | $`\Gamma f`$ is injective on $`\lvert z\rvert\le\frac12`$ for every $`f\in\mathcal S`$ | C1, C2 |
| | | $`\frac12`$ is sharp: for the Koebe function $`k`$ and $`\frac12<r\le1`$, $`\Gamma k`$ is not injective on $`\lvert z\rvert<r`$ | none |
| Theorem 1.2 | `theorem_1_2` | $`\mathrm{Re}\,Q_f(z,w)>0`$ for distinct $`z,w`$ with $`\lvert z\rvert=\lvert w\rvert\le\frac12`$ | C1, C2 |
| Prop. 4.1 | `proposition_4_1` | small angles, $`0<\theta\le2\arcsin\frac{17}{40}`$ (about 50.3°): $`\mathrm{Re}\,Q_f(z_\theta,\overline{z_\theta})\ge\sin^2(\theta/2)/80`$ | none |
| Prop. 6.1 | `proposition_6_1` | large angles, 135° to 180°: $`\mathrm{Re}\,Q_f(z_\theta,\overline{z_\theta})>\frac1{2000}`$ | none |
| Prop. 7.1 | `proposition_7_1` | middle angles, 50.3° to 135°: $`\mathrm{Re}\,Q_f(z_\theta,\overline{z_\theta})>0`$ | C1, C2 |
| Remark 8.2 | `remark_8_2` | the two explicit bounds, $`\sin^2(\theta/2)/80`$ for small and $`\frac1{2000}`$ for large angles, for all pairs $`z,w`$ at angular distance $`\theta`$ on a circle of radius $`r\le\frac12`$ | none |

The library also proves the steps on which these theorems rest, among them the formula for $`Q_f`$ through the Grunsky matrix (Proposition 5.1), the reduction to symmetric unitary matrices (Proposition 5.2, Corollary 5.5) and the bound from the even block (Lemmas 7.3 and 7.4, Proposition 7.5).

**What is assumed.** The statement file has two named hypotheses. They are the parts of Lemma 7.6 of the paper, which is **checked by computer outside Lean**. The programs and the outputs of the runs are in the [folder of the paper's checks](https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/v3.04/robinson-1947-one-half-conjecture).

- **C1**, `Check_7_6_i`: Lemma 7.6 (i), a function of four real variables is positive for angles from 50.3° to 90°, with interval arithmetic.
- **C2**, `Check_7_6_ii`: Lemma 7.6 (ii), the same for a second function and angles from 90° to 135°.

The outputs of a second run of these programs are listed in [`lean/COMPUTER_CHECKS.md`](lean/COMPUTER_CHECKS.md).

**What is proved here although the paper cites or computes it.** The paper cites two theorems about functions that are univalent in $`|\zeta|>1`$: the area theorem (Gronwall 1914), and the strong Grunsky inequality, by which the Grunsky matrix of such a function has norm at most $`1`$ (Grunsky 1939). Both are proved in `lean/Robinson/PlaneDegree/`. The proofs use four files on winding numbers and areas from the public library https://github.com/openai/math (Apache License 2.0). Lemma 4.8, which the paper checks by computer, is proved too: Lean's kernel computes the inequalities of all 256 cells with rational numbers.

**What is not needed.** The paper also cites the theorem of de Branges, $`|a_n|\le n`$ for $`f\in\mathcal S`$. It gives one of two lower bounds in Lemma 4.6. The other one is enough for Lemma 4.8 on all cells, so the Lean proof does without this theorem. The inequality $`|a_2|\le2`$ of Bieberbach follows from the area theorem.

So Lean does not prove the conjecture without hypotheses. It proves that it follows from Lemma 7.6 of the paper.

The guide in the folder [`lean`](lean/README.md) explains the definitions, the conditions of each theorem and how the proofs go.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
