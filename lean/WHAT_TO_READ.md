# What to read

This guide explains what the Lean files prove about *Robinson's (1947) one-half conjecture is true* and where to look.

## The short version

1. All definitions of the compared theorems are in `Robinson/Core.lean`.
2. `RegistryChallenge.lean` has the same definitions and the six theorems with open proofs.
3. `Robinson/MainTheorems.lean` has these theorems with their proofs, and seven more theorems of Sections 3, 5 and 7 on which they rest. The other files of the library have the steps.

To trust the result, read `RegistryChallenge.lean`. Lean checks the rest.

## The definitions

- **The class.** `InS f` says that f is holomorphic and injective on the unit disc with $f(0)=0$ and $f'(0)=1$. `Gam f` is $\Gamma f=\frac12(f+zf')$, and `Q f z w` is $Q_f(z,w)=1+\frac{zf'(z)-wf'(w)}{f(z)-f(w)}$. `koebe` is $z/(1-z)^2$.
- **Angles.** `zθ θ` is $z_\theta=\frac12e^{i\theta/2}$, `θ₀` is $2\arcsin\frac{17}{40}$, about 50.30°, and `deg x` is the angle of x degrees in radians.
- **Functions of a 2 × 2 matrix.** `chart α ψ ω` is the family of symmetric unitary matrices of Lemma 5.3. `Qrel` is $Q_{\mathrm{rel}}$ of Section 5, `Ufun`, `Rfun` and `Ffun` are U, R and F of Section 7, and `CP θ lam mu P` is $C_P(\theta)$ of Lemma 7.4. `Pmat` is the fixed matrix P.

**Not in the statement file, in `Robinson/Defs/Objects.lean`:** the Grunsky coefficients of a function in $\mathcal S$ (`IsGrunskyCoeff`), the odd square root (`IsOddRoot`), the blocks O and E and the 2 × 2 matrix $O_2$ (`O2`). In `Robinson/Defs/CellNumbers.lean`: the numbers of Lemma 4.8, from `nuPlus` to `dcap`, in the order of the lemma. In `Robinson/Defs/Exterior.lean`: the statements of the area theorem (`AreaTheorem`) and of the strong Grunsky inequality (`StrongGrunskyInequality`), which are proved. The proofs use all of these. The same file has the theorem of de Branges (`DeBrangesTheorem`), which only Lemma 4.4 (ii) of the library uses.

## The hypotheses

| Lean | Statement | Source | Used in |
| --- | --- | --- | --- |
| `Check_7_6_i` | Lemma 7.6 (i): $\mathrm{Re}\,F(M(\alpha,\psi,\omega))>0$ for θ from 50.3° to 90° | checked by computer, interval arithmetic on five bands | Theorems 1.1 and 1.2, Proposition 7.1 |
| `Check_7_6_ii` | Lemma 7.6 (ii): $\mathrm{Re}\,Q_{\mathrm{rel}}(M(\alpha,\psi,\omega))>0$ for θ from 90° to 135° | checked by computer, interval arithmetic on six bands | the same |

The two computer checks are steps of the paper. Lean has not computed them. The programs and the outputs of the runs are in the folder `robinson-1947-one-half-conjecture` of the paper's repository, at the [tag v3.04](https://github.com/david44hello/paper_robinson-1947-one-half-conjecture/tree/v3.04/robinson-1947-one-half-conjecture). They were run twice, see [COMPUTER_CHECKS.md](COMPUTER_CHECKS.md).

## The theorems and their conditions

| Paper | Lean | Conditions to know |
| --- | --- | --- |
| Theorem 1.1 | `theorem_1_1` | the first part is given both hypotheses. The sharpness has none, it is stated for radii up to 1, where $\Gamma k$ is defined |
| Theorem 1.2 | `theorem_1_2` | $0<r\le\frac12$ and distinct z, w with $\lvert z\rvert=\lvert w\rvert=r$, given both hypotheses |
| Prop. 4.1 | `proposition_4_1` | $0<\theta\le\theta_0$. No hypothesis |
| Prop. 6.1 | `proposition_6_1` | 135° ≤ θ ≤ 180°. No hypothesis |
| Prop. 7.1 | `proposition_7_1` | 50.3° ≤ θ ≤ 135°, given `Check_7_6_i` and `Check_7_6_ii` |
| Remark 8.2 | `remark_8_2` | $0<r\le\frac12$ and $0<\theta\le\pi$. The bound $\sin^2(\theta/2)/80$ holds for $\theta\le\theta_0$, the bound $\frac1{2000}$ for θ ≥ 135°. No hypothesis |

## How the proofs go

1. **From pairs of points to the disc (`Proofs/CircleToDisc.lean`).** Theorem 1.1 follows from Theorem 1.2. The paper uses the argument principle and the Jordan curve theorem. The Lean proof is another one: the derivative of $\Gamma f$ has no zero in $|z|<\frac12$ by the minimum principle, and a pair of points with equal values and smallest maximal modulus contradicts the open mapping theorem. So Lean needs none of these two theorems.
2. **Small angles (`Proofs/Prop41.lean` and the files `NearP_*`, `Lem43`, `Lem44*`, `Majorants`, `FirstVar`).** The function is compared with $u/(1-cu)^2$, seen from the midpoint of the two points. The area theorem bounds the difference, and Lemma 4.8 compares the numbers.
   **Without de Branges' theorem.** The paper uses $\lvert a_n\rvert\le n$ for the bound $1-\varsigma$ in Lemma 4.6, where $\Pi_-$ is the larger one of two lower bounds. In Lean $\Pi_-$ is the second one alone. Then $\Lambda$ is larger, and the inequalities of Lemma 4.8 are sharper than the printed ones. They hold on all cells. The bound $\lvert c\rvert\le1$ (Bieberbach) follows from the area theorem.
   **Lemma 4.8 (`Proofs/Cells/`)** is proved for all 256 cells. The only irrational number of a cell, $\sqrt{\eta^+}$, is replaced by rational bounds, in which the functions of the lemma are monotone. Then Lean's kernel computes the inequalities in exact rational arithmetic (`Check.lean`).
3. **The formula with the Grunsky matrix (`Proofs/Lem31.lean`, `Sec5G.lean`, `Sec5Finite.lean`, `Takagi.lean`).** Proposition 5.1 writes $Q_f$ with the odd block. Takagi's factorization and the minimum principle reduce the question to symmetric unitary matrices.
4. **Large angles (`Proofs/Sec6G.lean` and the files `Far*`).** Two explicit inequalities in one and two real variables, Lemmas 6.2 and 6.4, finish the proof. They are proved in Lean, after proofs by another mathematician (private communication, 2026).
5. **Middle angles (`Proofs/Sec7G.lean`, `Sec7Hol.lean`, `Sec7Lin.lean`).** The even block gives a correction term, and Lemma 7.6 gives the positivity.
6. **The area theorem and the strong Grunsky inequality (`PlaneDegree/`).** Let $H(z)=G(1/z)$ for a function $G(\zeta)=\zeta+b_0+b_1\zeta^{-1}+\dots$ that is univalent in $|\zeta|>1$, and let p be a polynomial. Then $p(H(z))=\sum_j\lambda_jz^{-j}+\sum_nc_nz^n$. The winding numbers of the images of circles and the integral of the Jacobian give $\sum n|c_n|^2\le\sum j|\lambda_j|^2$ (`coefficient_inequality`). For $p(x)=x$ this is the area theorem. For combinations of the Faber polynomials, which are constructed in `Faber.lean`, it gives the Grunsky inequality with the inequality of Cauchy and Schwarz. The files `LogIncrement`, `Degree`, `UnivalentArea` and `InjectiveDeriv` are from the public library https://github.com/openai/math.
7. **Tools.** The power series of a holomorphic function on the bidisc (`Proofs/BidiscSeries.lean`), the change of variables from $|\zeta|>1$ to the disc for the Grunsky inequality (`Proofs/GrunskyExterior.lean`), and the existence of the Grunsky coefficients (`Proofs/GrunskyExist.lean`) are proved.

## What is not covered

- **Lemma 7.6** is a hypothesis, in two parts, see above.
- **The theorem of de Branges** is not proved and not needed. Only Lemma 4.4 (ii) in the library has it as a hypothesis.
- **In the library, not compared:** the area theorem, the strong Grunsky inequality, the existence and uniqueness of the Grunsky coefficients (`grunsky_data`), Propositions 5.1 and 5.2, Corollary 5.5, Lemmas 7.3 and 7.4, Proposition 7.5, Lemmas 4.8, 6.2 and 6.4, and the other lemmas of Sections 2 to 8 except Lemma 2.2.
- **Lemma 2.2** (injective on one circle implies injective on the disc) is not proved. For Theorem 1.1 Lean uses `injOn_closedBall_of_spheres` in its place: injective on every circle up to the radius, and no critical point inside.
- **Proposition 2.4** (the reduction to one pair of points) has no statement of its own. Its steps are part of the proofs of Theorems 1.1 and 1.2.
- **Not in Lean:** the comparison with earlier results in the introduction, the figures and the tables.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
