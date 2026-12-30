# Relative subspace approximation

The Lean library proves separation of the field of curve periods from a field of complex numbers with controlled algebraic approximations. The main interface is [OrbitProof.Library](OrbitProof/Library.lean).

- [Admissible approximations](OrbitProof/Orbit/Basic.lean) specify the order of the quantifiers, the common denominator and the two groups of variables. [The field construction](OrbitProof/Orbit/Field.lean) gives `OrbitProof.orbitField` and the simultaneous approximation theorem.
- [The scalar estimate](OrbitProof/Estimates/Scalar.lean) takes the subspace theorem for a coefficient field as input. [The projective specialization](OrbitProof/Input/Subspace.lean) and [the period input](OrbitProof/Input/Periods.lean) supply that theorem for `Curves.periodField`.
- `OrbitProof.periodSeparation` gives linear disjointness over the algebraic numbers without any additional inputs. `OrbitProof.periodSeparationFull` also gives disjointness of the compositum from the algebraic closure of the approximation field over that field, and computes the intersection. [The formal embedding](OrbitProof/Algebra/Sharp.lean) keeps the two coefficient fields in separate tensor factors.

## Dependencies

Lean 4.35.0 and the mathlib revision are pinned in [lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml). The [vendored sources](vendor/oai/README.md) record their origin, the port and the Apache 2.0 license. The curve-period subspace theorem and the result about π enter the present library. The theorem on logarithms of algebraic numbers is included for the companion paper on rounded powers. Both entry points share one copy of their common dependencies.

## Reproduction

With elan and Git installed, run the following commands in the repository root.

```sh
lake exe cache get
lake build
lake build OAI
lake env lean checks/VerifyExternal.lean
```

The default target builds the separation library. The second build adds the remaining external modules, including the logarithm theorem. The [audit](checks/VerifyExternal.lean) checks the statements of the unconditional separation results and enumerates the declarations in the library and the two upstream import closures. It requires the transitive axioms of each declaration to be a subset of `propext`, `Classical.choice` and `Quot.sound`. No precompiled Lean files are distributed.
