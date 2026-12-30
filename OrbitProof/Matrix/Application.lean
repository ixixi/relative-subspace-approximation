module

public import OrbitProof.Matrix.Weak
public import OrbitProof.Nearest.Shift
public import OrbitProof.Matrix.Parameters
public import OrbitProof.Matrix.Height
public import OrbitProof.Estimates.WeightPlus

/-! Product bounds for all numerators and small parameters from ST and R0. -/

@[expose] public noncomputable section
namespace OrbitProof

variable {Ω : IntermediateField k ℂ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {X : Matrix I J (composite Ω)}

theorem R0.parameters (hΩ : ST Ω) (hr : R0 X) (hx : ∀ i j, (X i j : ℂ).im = 0) :
    ParameterBound (composite Ω).val.toRingHom X :=
  params (weightAndRank hΩ) (hr.allRanks (separation hΩ)) hx

theorem R0.shift (hΩ : ST Ω) (hr : R0 X) (hx : ∀ i j, (X i j : ℂ).im = 0) :
    ShiftBound (composite Ω).val.toRingHom X :=
  OrbitProof.shift (hr.parameters hΩ hx)

theorem R0.nearestShift (hΩ : ST Ω) (hr : R0 X) (hx : ∀ i j, (X i j : ℂ).im = 0) :
    NearestShiftBound (composite Ω).val.toRingHom X :=
  OrbitProof.nearestShift (hr.shift hΩ hx)

end OrbitProof
