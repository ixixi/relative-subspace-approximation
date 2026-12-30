module

public import Mathlib
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations

/-! # Compatibility of the two conventions for absolute height -/

public section
namespace OrbitProof

open NumberField IntermediateField OAI.NumberTheory.Transcendence.Arith

/-- Mathlib computes the absolute height using the simple extension. The
normalized height used for the product formula is invariant under inclusion. -/
theorem absLogHeight_eq (z : ℂ) (hz : IsIntegral ℚ z) :
    absLogHeight₁ z = height z := by
  have : FiniteDimensional ℚ ℚ⟮z⟯ := adjoin.finiteDimensional hz
  have : NumberField ℚ⟮z⟯ := {}
  let x := AdjoinSimple.gen ℚ z
  have h : height z = height x := height_map (algebraMap ℚ⟮z⟯ ℂ) x
  rw [h, height_eq, absLogHeight₁, absMulHeight₁, dite_eq_left hz,
    Real.log_rpow (Height.mulHeight₁_pos x), Height.logHeight₁, div_eq_mul_inv, mul_comm]

theorem absLogHeight_coe {K : IntermediateField ℚ ℂ} [NumberField K] (x : K) :
    absLogHeight₁ (x : ℂ) = height x := by
  have hx : IsIntegral ℚ (x : ℂ) :=
    (Algebra.IsIntegral.isIntegral x).map K.val
  rw [absLogHeight_eq _ hx]
  exact height_map K.val x

end OrbitProof
