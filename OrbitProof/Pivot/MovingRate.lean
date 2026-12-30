module

public import OrbitProof.Pivot.DetEstimate
public import OrbitProof.Estimates.WeightSpec

/-!
# Passing the row rates to the normalized residual

The one-unit discrepancy between the auxiliary scale and the logarithmic
height is absorbed only after the positive lower bound on weights is fixed.
-/

@[expose] public section

open Matrix Filter Topology Asymptotics

namespace OrbitProof

variable {I D : Type} [Fintype D] [Fintype I]

theorem norm_complex_intVec (a : D → ℤ) :
    ‖fun d => (a d : ℂ)‖ = vecHeight a := by
  have he (d : D) : ‖(a d : ℂ)‖ = ((a d).natAbs : ℝ) := by
    rw [← norm_natAbs, Complex.norm_natCast]
  unfold vecHeight
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [he]
    exact Nat.cast_le.mpr (Finset.le_sup (f := fun d => (a d).natAbs) (Finset.mem_univ i))
  · cases isEmpty_or_nonempty D with
    | inl h =>
      simp [norm_nonneg]
    | inr h =>
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => (a i).natAbs)
      rw [hi, ← he i]
      exact norm_le_pi_norm (fun d => (a d : ℂ)) i

theorem norm_intVec_scaled {a : D → ℤ} (ha : 0 < vecHeight a) :
    ‖(vecHeight a : ℂ)⁻¹ • (fun d => (a d : ℂ))‖ = 1 := by
  rw [norm_smul, norm_complex_intVec, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha, inv_mul_cancel₀ ha.ne']

/-- Keep the whole exponential rate and give all finite losses to a single
sublinear error. The maximum avoids taking logarithms at zero. -/
theorem sublinear_error {N u : ℕ → ℝ} {δ : ℝ} (hN : Tendsto N atTop atTop)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, u n ≤ Real.exp ((-δ + ε) * N n)) :
    ∃ r : ℕ → ℝ, r =o[atTop] N ∧ ∀ n, u n ≤ Real.exp (-δ * N n + r n) := by
  let v := fun n => max (u n) (Real.exp (-δ * N n))
  let r := fun n => Real.log (v n) - -δ * N n
  have hv (n : ℕ) : 0 < v n := (Real.exp_pos _).trans_le (le_max_right _ _)
  have hr (n : ℕ) : 0 ≤ r n :=
    sub_nonneg.mpr ((Real.le_log_iff_exp_le (hv n)).mpr (le_max_right _ _))
  refine ⟨r, isLittleO_iff.mpr ?_, fun n => ?_⟩
  · intro ε hε
    filter_upwards [hN.eventually (eventually_ge_atTop 0), hu ε hε] with n hn hu'
    rw [Real.norm_eq_abs, abs_of_nonneg (hr n), Real.norm_eq_abs, abs_of_nonneg hn]
    have hlog : Real.log (v n) ≤ (-δ + ε) * N n := by
      rw [Real.log_le_iff_le_exp (hv n)]
      exact max_le hu' (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hε.le) hn))
    unfold r
    linarith
  · rw [show -δ * N n + r n = Real.log (v n) by unfold r; ring, Real.exp_log (hv n)]
    exact le_max_left _ _

/-- Allows N equal to the ceiling of log H, including subsequences. -/
theorem normalized_rate {a : ℕ → D → ℤ} {N : ℕ → ℝ} {b : ℕ → ℂ}
    {P : ℕ → Matrix I D ℂ} {δ : ℝ} {weight : I → ℝ}
    (hw : ∀ i, δ ≤ weight i)
    (hN : Tendsto N atTop atTop)
    (hh : ∀ᶠ n in atTop, 0 < vecHeight (a n) ∧ N n - 1 ≤ Real.log (vecHeight (a n)))
    (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hr : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ‖(P n *ᵥ (fun d => (a n d : ℂ))) i‖ ≤
        ‖b n‖ * Real.exp ((1 - weight i + ε) * N n)) :
    ∃ r : ℕ → ℝ, r =o[atTop] N ∧ ∀ n, ‖((b n)⁻¹ • P n) *ᵥ
      ((vecHeight (a n) : ℂ)⁻¹ • (fun d => (a n d : ℂ)))‖ ≤
      Real.exp (-δ * N n + r n) := by
  apply sublinear_error hN
  intro ε hε
  have hres := eventually_all.mpr (fun i => hr i (ε / 2) (by positivity))
  filter_upwards [hh, hb, hN.eventually (eventually_ge_atTop (2 / ε)), hres]
    with n hh' hb' hlarge hres'
  obtain ⟨hpos, hlog⟩ := hh'
  have hn : 0 ≤ N n := le_trans (by positivity) hlarge
  have h₁ := (div_le_iff₀ hε).mp hlarge
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  rw [smul_mulVec, mulVec_smul, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul,
    norm_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    inv_mul_le_iff₀ (norm_pos_iff.mpr hb'), inv_mul_le_iff₀ hpos]
  refine (hres' i).trans ?_
  rw [mul_left_comm (vecHeight (a n))]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  conv_rhs => lhs; rw [← Real.exp_log hpos]
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (hw i) hn]

theorem ceil_scale_of_log {a : ℕ → D → ℤ}
    (h : Tendsto (fun n => vecHeight (a n)) atTop atTop) :
    ∀ᶠ n in atTop, 0 < vecHeight (a n) ∧
      (⌈Real.log (vecHeight (a n))⌉₊ : ℝ) - 1 ≤ Real.log (vecHeight (a n)) := by
  filter_upwards [h.eventually (eventually_ge_atTop 1)] with n hn
  refine ⟨lt_of_lt_of_le zero_lt_one hn, ?_⟩
  have he := Nat.ceil_lt_add_one (Real.log_nonneg hn)
  linarith

end OrbitProof
