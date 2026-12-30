# Reading and checking the proofs

The [paper](../paper/main.pdf) states the general results for a field $\Omega$ satisfying a projective subspace theorem. The [independent statement](../OrbitReview/Challenge.lean) specifies the explicit family in Section 9 using only mathlib definitions. The [solution](../OrbitReview/Solution.lean) proves this statement without a subspace theorem assumption.

The [claim table](claims.tsv) lists the TeX labels and fully qualified declaration names for each argument. The [module table](modules.tsv) includes the supporting files, even when a step has no separate number in the paper. A module name corresponds to a file path with dots replaced by slashes and the extension `.lean`. In the following guide names without a prefix are in `OrbitProof`.

## Assumptions and conclusions

| Location | Claims | Reading guide |
| --- | --- | --- |
| Section 2, Lemma 2.1 | CP, PI, ST | [Period inputs](../OrbitProof/Input/Periods.lean) and [specialization](../OrbitProof/Input/Subspace.lean) give [`periodST`](../OrbitProof/Library.lean#L21). The curve and its regular differential forms are defined over the algebraic numbers. See [the generating integrals](../vendor/oai/OAI/NumberTheory/Transcendence/Curves/PeriodDefs.lean). For dimension one use the product formula. |
| Definition 2.2 | E | [Admissibility](../OrbitProof/Orbit/Basic.lean) fixes the Galois field, the primes, the first group of variables and its degree and height constants before the precision. `joint_approximation` takes a finite family with one denominator. `integer_of_places` and `IsAuxUnit.abv_eq_one` translate the finite-place restrictions. |
| Section 3 | STAB, GROW, PLANE, BLOCK, LIFT | The diagonal extraction precedes dimension counts. The [filtered plane](../OrbitProof/Filtration/Result.lean) uses a chart with a maximal complementary minor. Block independence holds for each coordinate basis. The lift preserves the monomial columns. |
| Section 4 | DOM, SCALE, PIVOT, TENSOR, COST | [Specialization](../OrbitProof/Algebra/Domain.lean) proves the tensor ring is a domain. `scales` and `pivot` select replacement columns. `blockExpansion_atPlace` gives both formal and numerical expansions. `columnCostAtPlaces` bounds the cost with the same integer for all columns. |
| Section 5, Lemma 5.1 | SCALAR | [The scalar estimate](../OrbitProof/Estimates/Scalar.lean) chooses its threshold before the second group and coefficients. In `scalarEstimateAtPlaces`, the two blocks take values in the fixed Galois number field before any conjugates are added. |
| Theorem 5.2 | SEP, SHARP | `separationFull` assumes `ST Ω`. [The curve-period specialization](../OrbitProof/Library.lean) supplies this input in `periodSeparationFull`. The [formal embedding](../OrbitProof/Algebra/Sharp.lean) sends coefficients from $\Omega$ to the left and those from $E$ to the right. Plane coordinates also enter on the right. |
| Theorem 6.1 | W, DET, WPLUS | `weight` gives the inequality on its own. `weightAndRank` gives both conclusions on one plane. [The rank formulation](../OrbitProof/Estimates/RankForm.lean) measures both bases over the formal field. The positive rows include the coordinates whose limiting size exponents are below one. |
| Section 7, Lemmas 7.1 and 7.2 | R0, ADD | `R0.transfer` applies the numerical determinant test to formal restrictions. `R0.rows` passes it to row submatrices. `addWeights` uses the rank loss after removing the smaller coordinates. |
| Theorem 2.3 and Section 9 | RPP, RP, R | [The general application](../OrbitProof/Matrix/Application.lean) uses `ST Ω`, the determinant test and reality of the coefficients. `R0.parameters` allows all integer numerators. `R0.shift` allows a fixed shift. `R0.nearestShift` uses nearest integers. Under (R0), the [homogeneous proof](../OrbitProof/Matrix/Weak.lean) uses (W) without (W+). |
| Corollary 8.1 | WR | `Wr.remainder_determinant` relates the remainder matrix to derivatives. `shifted_remainders` verifies the determinant hypothesis for arbitrary real matrix shifts over $E$. |
| Sections 1, 6, 8 and 9 | LAMBDA, EXPLICIT | `factorialOrbit` gives membership of Liouville's constant. `factorialNoFixedLines` and `factorialNearestFails` delimit the conclusion. `explicit_outside` places the sum with $\pi$ in the required range. [The explicit theorems](../OrbitProof/Examples/Explicit.lean) cover equation (1) and the full comparison. |
| Corollary 8.2 | POWER | `power_approximation` gives the supremum for integer polynomials of each positive degree bound. Heights include the constant coefficient. |
| Sections 8 and 9 | OPT | [`optimal_sequence`](../OrbitProof/Examples/OptimalSequence.lean) chooses the pairs before the exponents. [`auxiliary_sequence`](../OrbitProof/Examples/AuxiliarySequence.lean) does the same for rectangular boxes. [`shift_counterexample_sequence`](../OrbitProof/Examples/ShiftSequence.lean) gives one shift outside the compositum and an eventual violation along the sequence defining it. `Approx.endpoint` covers the cancellation with unrestricted auxiliary parameters. |

## Audit scope

Run the [commands in the repository root](../README.md#reproduction) after building the sources.

- [Verify.lean](Verify.lean) checks the main types, enumerates local declarations by defining module and computes their transitive axiom sets. It checks the claim table, module table, labels, required conclusions and the import graph starting at `OrbitProof`. It traces proof dependencies for the unconditional separation theorem, both routes to product bounds, the explicit solution and the three sequence theorems.
- [VerifyExternal.lean](VerifyExternal.lean) checks the complete union of the two upstream entry points and the separation library. It verifies both the source inventory and the import graph from those three roots. The individual `import all` statements expose private declarations and proof bodies to the audit.
- [VerifyFinal.lean](VerifyFinal.lean) imports the solution alone, prints the comparison theorem and its axioms, and checks that the statement text agrees with the reference. The [comparator configuration](../comparator.json) requests the separate kernel comparison for this single declaration.

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The reference file deliberately leaves the proof open and is excluded from every solution import. The checks connect source files, declarations and labelled passages. Reading the mathematical hypotheses and the parameter order in each passage remains essential to assessing its meaning.
