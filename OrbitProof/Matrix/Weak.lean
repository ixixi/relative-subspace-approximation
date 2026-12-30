module

public import OrbitProof.Matrix.Transfer
public import OrbitProof.Estimates.Weight
public import OrbitProof.Nearest.Bound

/-! The homogeneous conclusion using the weak inequality alone. -/

@[expose] public noncomputable section
namespace OrbitProof

variable {Ω : IntermediateField k ℂ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {X : Matrix I J (composite Ω)}

theorem R0.nearest (hΩ : ST Ω) (hr : R0 X) (hx : ∀ i j, (X i j : ℂ).im = 0) :
    NearestBound (composite Ω).val.toRingHom X :=
  OrbitProof.nearest (weight hΩ) (hr.allRanks (separation hΩ)) hx

end OrbitProof
