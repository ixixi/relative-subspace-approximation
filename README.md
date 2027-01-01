# A relative subspace theorem and sharp multiplicative approximation with sparse perturbations

**[YURI ODAGIRI](https://orcid.org/0009-0001-2250-1784)** · Preprint · 31 December 2026

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Proof guide](checks/README.md) · [Independent statement](OrbitReview/Challenge.lean)

Let $x=\pi+\sum_{j\ge1}10^{-j!}$. Fix a finite set of primes, and let $a_{\rm out}$ be the part of $|a|$ left after removing these primes, with $0_{\rm out}=1$. For every $\epsilon>0$ and all integers $u,v$ of sufficiently large height $H=\max(|u|,|v|)$, the inequality

$$
u_{\rm out} v_{\rm out} (p_1)_{\rm out} (p_2)_{\rm out}
\left|x^2u+2x^3v-p_1\right|
\left|2xu+3x^2v-p_2\right|\ge H^{2-\epsilon}
$$

holds for **all** integer numerators $p_1,p_2$. The height threshold is independent of those numerators. See [the proof of this example](OrbitProof/Examples/Explicit.lean#L14-L25).

**Lean 4 formalization.** All four theorems, twelve lemmas and three corollaries in the paper are [proved in Lean 4](checks/claims.tsv). The proofs use at most the three standard axioms `propext`, `Classical.choice` and `Quot.sound`. None relies on an unproved external theorem.

## What the general theorem says

The [general theorem](OrbitProof/RealPlanes/Final.lean#L62-L65) applies to every subfield $\Omega$ of $\mathbb C$ containing the algebraic numbers and satisfying the [projective subspace theorem](OrbitProof/Input/Subspace.lean#L31-L38) `ST Ω` of Section 2. The field $E$ consists of numbers with the approximation property in Definition 2.2. Its two groups of variables have different height constraints. Theorem 5.2 proves linear disjointness of $\Omega$ and $E$ over the algebraic numbers. Theorem 6.1 gives two restrictions on a single real limiting plane.

Write $F=\Omega E$ and let $\bar E$ be the algebraic closure of $E$ in the complex numbers. For a real $n$ by $m$ matrix $X$ over $F$, assume that $\det([X\mid-I_n]C)$ is nonzero for every full column rank $(m+n)$ by $n$ matrix $C$ over $\bar E\cap\mathbb R$. This restriction to real test matrices matters. At the same $x$ as above, the [matrix with rows $(x,-x^2)$ and $(x^2,x)$](OrbitProof/RealExample/Final.lean) passes the real test but fails the complex one (Example 8.3).

Fix real $Y,b$ over $F$ and $0<\tau\le1$. Write $\Pi(w)$ for the product of the parts away from the chosen primes of all coordinates of $w$. Theorem 2.3 gives

$$
\Pi(q)\Pi(h)\Pi(p)\prod_{i=1}^{n}|(Xq+Yh+b-p)_i|
\ge H^{n-\epsilon}
$$

for every $\epsilon>0$, all integer $q$ with sufficiently large $H=\lVert q\rVert_\infty$, all integer $h$ with $|h_j|\le H^{1-\tau}$, and all integer $p$. No effective threshold is claimed. Section 9 shows how unrestricted real shifts can violate the estimate.

For the field of curve periods, [`periodST`](OrbitProof/Library.lean#L21-L22) proves `ST Ω` in Lean by [specializing](OrbitProof/Input/Subspace.lean#L42-L74) the [projective subspace theorem](vendor/oai/OAI/NumberTheory/Transcendence/CurvePeriods/PolynomialApproximation.lean#L17-L18). The [explicit bounds](OrbitProof/Examples/Explicit.lean) for $x=\pi+\sum_{j\ge1}10^{-j!}$ therefore require no additional subspace hypothesis.

Corollary 8.1 verifies the determinant condition for remainders modulo $(Z-x)^n$ at every real $x\in F\setminus E$, including the explicit value above for the field of curve periods. [Corollary 8.2](OrbitProof/Corollaries.lean) gives $w_d(x)=d$ for all $d\ge1$. The [comparison theorem](OrbitReview/Solution.lean) takes all dimensions and allows arbitrary rational polynomials evaluated at that explicit value for the parameters and shift.

## Simultaneous sharpness

For the lower bound only $X$ has to pass the test. To show sharpness, suppose that the full matrix $[X\mid Y]$ passes it. Fix $0<\tau<1$, set $b=0$, and choose any nonnegative exponents $v_i$ of sum $m+k_0(1-\tau)$, where $k_0$ is the number of columns of $Y$. [Theorem 8.4](OrbitProof/Simultaneous/Final.lean) and [Corollary 8.6](OrbitProof/OptimalFamily/Final.lean) give a single sequence of triples $(q,h,p)$ with $H\to\infty$ and the stated bounds on $h$. The errors have sizes $H^{-v_i+o(1)}$. For every fixed finite set of primes the product on the left has size $H^{n+o(1)}$, and lowering any one coordinate power in the three integer products breaks the bound for sufficiently small $\epsilon>0$. The triples are chosen before the primes, the coordinate and its new power. The full remainder matrix gives examples in every dimension. At $\tau=1$ every auxiliary factor equals one.

## Scope of the comparison

The [comparison](comparator.json) selects just [`OrbitReview.wronskian_perturbed`](OrbitReview/Solution.lean), the explicit family in [Section 9](paper/main.pdf). Write $x=\pi+\sum_{j\ge1}10^{-j!}$. For $n,m\ge1$, column $j$ of $X$ lists the coefficients in degrees $0$ through $n-1$ of the remainder of $Z^{n+j}$ modulo $(Z-x)^n$, starting at $j=0$. Choose any $k\ge0$ auxiliary columns and any fixed rational polynomials in $x$ for the entries of $Y$ and $b$.

For each such choice, finite set of primes, $0<\tau\le1$ and $\epsilon>0$, one threshold works in the displayed product bound for all $q,h,p$ in the stated ranges. The case $k=0$ permits a shift with no auxiliary columns. The [proof](OrbitProof/Examples/Explicit.lean) supplies `periodST` and verifies the determinant condition. The broader results and sharpness statements above have their own [checks](checks/README.md).

## Reproduction

With elan and Git installed, run these commands from the repository root.

~~~sh
lake exe cache get
lake build
lake build OAI OrbitReview.Solution
lake env lean checks/Verify.lean
lake env lean checks/VerifyExternal.lean
lake env lean checks/VerifyFinal.lean
~~~

The [toolchain](lean-toolchain) pins Lean 4.35.0 and the [Lake configuration](lakefile.toml) pins mathlib. The default target builds the proof of the paper. The second build adds the solution and the rest of the external library. On Linux, run the separate comparison with the Lean toolchain's sandbox dependencies installed.

~~~sh
lake build OrbitReview.Challenge
lake comparator
~~~

The [reference](OrbitReview/Challenge.lean) has one intentional proof hole and stays outside the solution and audit import graphs. The [proof guide](checks/README.md#audit-scope) explains how the checks trace the proofs and their axiom dependencies through the imported library. To typeset the paper, copy [main.tex](paper/main.tex) into an empty directory and run the following command there.

~~~sh
latexmk -pdf -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
~~~

## Sources and preparation

The [vendored sources](vendor/oai/README.md) record their origin, compatibility edits and [Apache 2.0 license](vendor/oai/LICENSE). This paper uses the projective subspace theorem for curve periods and the results about $\pi$. The theorem on logarithms of algebraic numbers is included for the companion paper on rounded powers. The two entry points share a single copy of their common dependencies.

The paper is available on [Hexagon](https://hexagonmath.org/abs/2612.12916v1) and [Zenodo](https://doi.org/10.5281/zenodo.25820993). The paper and TeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The project's own code and comparison files are under [Apache-2.0](LICENSE).

YURI ODAGIRI is responsible for the formalization and understands parts of the work. AI systems generated most of it. Only AI agents reviewed the Lean code. Earlier versions of the paper also received external AI review.

Yuri Odagiri supplied the source material and commissioned development, formalization and review. OpenAI Codex agents using GPT-6 developed proofs, implemented and checked the Lean formalization, adapted the upstream library to Lean 4.35.0 and reviewed, revised and proofread the English preprint. See [citation information](CITATION.cff) and [formalization metadata](formalization.yaml).
