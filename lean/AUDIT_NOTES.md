# Notes on scope

## Assumptions

No file declares an axiom. Two statements are hypotheses of the theorems that use them. They are definitions of type `Prop` in `Core.lean`.

They are the two parts of Lemma 7.6 of the paper, which is checked by computer outside Lean:

- `Check_7_6_i` and `Check_7_6_ii` in `proposition_7_1`, in `theorem_1_2` and in the first part of `theorem_1_1`.

`proposition_4_1`, `proposition_6_1`, `remark_8_2` and the second part of `theorem_1_1` have no hypothesis.

**Is a step of the paper hidden in a hypothesis?** Yes, two steps, and each one is named: Lemma 7.6 (i) and Lemma 7.6 (ii). The hypotheses state this lemma as the paper prints it. The paper proves it with programs, and Lean has not run or checked these programs. There is no other such step. Lemma 4.8, which the paper also proves with a program, is proved in Lean. The area theorem and the strong Grunsky inequality, which the paper cites, are proved here (`PlaneDegree.area_theorem` and `PlaneDegree.strong_grunsky_inequality`). So are the change of variables $G(\zeta)=1/g(1/\zeta)$, which brings the Grunsky inequality from $|\zeta|>1$ to the disc, and the power series of a holomorphic function on the bidisc.

## The computer checks

| Lean | Paper | Program | Output |
| --- | --- | --- | --- |
| `Check_7_6_i` | Lemma 7.6 (i) | `middle/programB/holq_support_tree_arb.py` | five files `middle/results/HOLQ_JOINT_*.json` |
| `Check_7_6_ii` | Lemma 7.6 (ii) | `middle/programB/holq_peer_tree_arb.py` | the six files `middle/results/HOLQ_90_95_Arb001.json` to `HOLQ_125_135_Arb001.json` |

The paths are in the folder `robinson-1947-one-half-conjecture` of the paper's repository, at the [tag v3.04](https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/v3.04/robinson-1947-one-half-conjecture). The programs use the interval arithmetic of Arb and stored subdivisions of the boxes into 304,664 pieces. Some pieces are divided further, so the programs check 311,506 boxes (Table 3 of the paper). The library states Lemma 7.6 also for each of the eleven bands of Table 3 and proves that the bands give the lemma (`Robinson/ComputerChecked.lean`). A second run of both programs is in [COMPUTER_CHECKS.md](COMPUTER_CHECKS.md).

The paper checks more steps with programs, in exact rational arithmetic: two polynomial certificates of Section 4 (Lemmas 4.3 and 4.5), the 256 cells of Lemma 4.8, and in version 4 of the paper the covers by rational cells in Lemmas 6.2 and 6.4. All five are proved in Lean, and Lean does not use the output of these programs.

## Proofs that differ from the paper

- **Theorem 1.1 from Theorem 1.2.** The paper uses the argument principle and the Jordan curve theorem. The Lean proof uses the minimum principle, the open mapping theorem and compactness.
- **Lemma 4.8.** The paper computes with exact rational bounds on each cell. The Lean proof does this too, with bounds of its own: `Good` in `Proofs/Cells/Formulas.lean` lists the inequalities, `Check.lean` computes them in the kernel, and `Lemma48.lean` derives the lemma from them.
- **Lemmas 6.2 and 6.4.** They are proved in Lean, after proofs by another mathematician (private communication, 2026). Version 4 of the paper checks them with exact rational arithmetic.

- **The area theorem and the strong Grunsky inequality.** The paper cites them. The Lean proof gets both from one inequality for polynomials of a univalent function, by winding numbers and the integral of the Jacobian. Four files of this proof are from the public library https://github.com/openai/math, commit 25d68c07, under the Apache License 2.0. Each of them says so at the top.

- **Proposition 4.1 without the theorem of de Branges.** The paper uses $|a_n|\le n$ in Lemma 4.4 (ii), for the bound $1-\varsigma(y_0)$ in Lemma 4.6. There $\Pi_-$ is the larger one of this number and $\hat\Pi_--\sqrt{\eta^+}\,\mathfrak h[Z_1]$. In Lean `PiLowOf` is the second number alone. It is at most the printed $\Pi_-$, so $\Lambda$ is at least the printed one, and the Lean form of Lemma 4.8 implies the printed one. The bound $|c|\le1$, which the paper takes from Bieberbach's inequality, follows from the area theorem (`cOf_norm_le`). Lemma 4.4 (ii) is in the library, with `DeBrangesTheorem` as its hypothesis, and no other theorem uses it.

## Conventions

- **Functions on the disc.** A function in $\mathcal S$ is a function $f:\mathbb C\to\mathbb C$ of which only the values on the open unit disc matter.
- **Degrees.** Angles in the names of the ranges are in degrees. `deg x` is $x\pi/180$, and `PhiS` and `PhiP` take the angle in degrees.
- **Letters.** `kappa` is $m_+$, and `cA`, `cB`, `cC` are $m_{uu}$, $m_{vv}$, $m_{uv}$.

## Default values

Lean gives a value to every expression, for example 0 to $x/0$. The statements avoid these cases:

- **Quotients.** $f(z)\ne f(w)$ for distinct points of the disc, because f is injective. The Koebe function has a pole at 1, and the discs in `theorem_1_1` do not contain it. In `Qrel` the number χ is not 0 for $0<\theta\le\pi$, and $l_{11}$ is positive there.
- **Derivatives.** `deriv` is used for f at points of the disc, where f is holomorphic, and for the Koebe function inside the disc.
- **Logarithms.** `Delta` uses the principal logarithm of $1+\chi$ and $1-\chi$, which are not on the cut for matrices of norm at most 1.
- **Infinite sums.** The statement file has none. In the library `AreaTheorem` states the summability together with the bound, and `StrongGrunskyInequality` speaks about finite sums, with a double series that converges absolutely by hypothesis.
- **Inverse matrix.** `P⁻¹` occurs for the fixed matrix P only, which is positive definite.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
