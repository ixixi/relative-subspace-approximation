# Curve periods and logarithms

The Lean sources under `OAI/` come from
[OpenAI's mathematics repository](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean)
at revision `0364b3e06d1c3b91010358658966a9ae79491f15`.
The [Apache License 2.0](LICENSE) is reproduced from that revision.

The two import closures comprise 1,169 modules. Of these, 641 are shared.

| Entry point under `OAI.NumberTheory.Transcendence` | Modules | Use |
| --- | ---: | --- |
| [CurvePeriods.ApproximationAndSubspace](OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean) | 952 | Projective subspace theorem for curve periods and transcendence of π |
| [MixedTate.NumericalPeriods](OAI/NumberTheory/Transcendence/MixedTate/NumericalPeriods.lean) | 858 | Algebraic independence of rationally linearly independent logarithms of algebraic numbers |

We use the projective theorem in the form
`CurvePeriods.curve_period_subspace_theorem`. Its coefficient field
`CurvePeriods.PeriodComplex` is the restriction of `Curves.periodField` to
the rational base field. The membership criterion
`CurvePeriods.mem_periodComplex` is definitional. The results
`Curves.pi_mem_periodField` and `Curves.log_mem_periodField` thus apply
to that same field. The second entry point supplies
`MixedTate.algebraicIndependent_logarithms` for an arbitrary index type.

## Port to Lean 4.35.0

The original toolchain is Lean 4.34.1 with mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The present files use Lean
4.35.0 with mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
The proof library is built with `autoImplicit = false`.
All imports outside `OAI` come from Lean, mathlib or its dependencies.

A notice at the beginning of each modified file identifies the port.
The relative path beneath `lean/` in the upstream revision is the same
as the relative path in this directory. Of the 1,169 files, 1,132
are byte-identical to the original and 37 carry compatibility edits.
The edits make imports and instances explicit, update renamed lemmas
and adapt changes in argument lists and representations. In particular,
maps between homotopy classes of loops and fundamental group elements
use `FundamentalGroup.fromPath` and `FundamentalGroup.toPath`. The loop
algebra uses the induced linear equivalence on finitely supported functions.
For thirteen common files, the fixes follow the
[earlier Lean 4.35.0 port in rounded-powers-hilbert](https://github.com/ixixi/rounded-powers-hilbert/tree/a81a22fd75c92364d38327112881fb480e81a4da/vendor/vojta).

From the project root, build both entry points with

```sh
lake build OAI.NumberTheory.Transcendence.CurvePeriods.ApproximationAndSubspace \
           OAI.NumberTheory.Transcendence.MixedTate.NumericalPeriods
```
