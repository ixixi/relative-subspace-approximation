module

public import OAI.NumberTheory.Transcendence.Curves.PeriodBasic
public import OAI.NumberTheory.Transcendence.CurvePeriods.PolynomialApproximation

/-! The curve-period field in the projective theorem is used throughout. -/

public section

namespace OrbitProof

open OAI.NumberTheory.Transcendence

theorem curvePeriodProjective :
    CurvePeriods.GeneralProjective (Curves.periodField.restrictScalars ℚ) :=
  CurvePeriods.curve_period_subspace_theorem

theorem piBridge :
    (Real.pi : ℂ) ∈ Curves.periodField ∧ Transcendental ℚ Real.pi :=
  ⟨Curves.pi_mem_periodField, CurvePeriods.Approx.PiTranscendental.assembled⟩

theorem real_not_mem_algebraicClosure {x : ℝ} (ht : Transcendental ℚ x) :
    (x : ℂ) ∉ algebraicClosure ℚ ℂ := by
  intro hx
  have h : Transcendental ℚ (algebraMap ℝ ℂ x) :=
    (transcendental_algebraMap_iff (algebraMap ℝ ℂ).injective).mpr ht
  exact h (mem_algebraicClosure_iff.mp hx)

end OrbitProof
