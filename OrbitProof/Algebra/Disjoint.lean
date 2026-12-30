module

public import OrbitProof.Algebra.Separation
public import OrbitProof.Estimates.Scalar

/-! Linear disjointness for any coefficient field admitting the subspace estimate. -/

public section

namespace OrbitProof

theorem separation {Ω : IntermediateField k ℂ} (hΩ : ST Ω) :
    Ω.LinearDisjoint orbitField :=
  separation_of_scalar (scalarEstimate hΩ)

end OrbitProof
