module

public import OrbitProof.Pivot.BlockDet
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

/-!
# Uniform cofactor bounds and the numerical determinant estimate

The sup norm is used throughout. No a priori lower bound on the denominator
of the stacked determinant is imposed.
-/

@[expose] public section

open Matrix Filter Topology Asymptotics

namespace OrbitProof

variable {I D : Type*} [Fintype I] [Fintype D]

theorem mulVec_sup_bound (A : Matrix D I ℂ) (x : I → ℂ) {K : ℝ}
    (hk : 0 ≤ K) (hA : ∀ i j, ‖A i j‖ ≤ K) :
    ‖A *ᵥ x‖ ≤ Fintype.card I * (K * ‖x‖) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [mulVec_apply_eq_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, K * ‖x‖ := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hA i j) (norm_le_pi_norm x j) (norm_nonneg _) hk
    _ = _ := by simp

theorem chart_norm_lower (C : Matrix D I ℂ) (v : I → ℂ)
    (hC : ∀ i j, ‖C i j‖ ≤ 1) (hv : ‖C *ᵥ v‖ = 1) :
    1 ≤ Fintype.card I * ‖v‖ := by
  simpa [hv] using mulVec_sup_bound C v zero_le_one hC

theorem chart_norm_lower_div [Nonempty I] (C : Matrix D I ℂ) (v : I → ℂ)
    (hC : ∀ i j, ‖C i j‖ ≤ 1) (hv : ‖C *ᵥ v‖ = 1) :
    1 / (Fintype.card I : ℝ) ≤ ‖v‖ := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]
  exact chart_norm_lower C v hC hv

variable [DecidableEq I]

theorem bounded_cofactors {M : ℕ → Matrix I I ℂ} {L : Matrix I I ℂ}
    (hm : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 (L i j))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ i j, ‖(M n).adjugate i j‖ ≤ K := by
  have hm' : Tendsto M atTop (𝓝 L) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hm i)
  let K := ‖fun i j => L.adjugate i j‖ + 1
  refine ⟨K, by unfold K; positivity, ?_⟩
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  have hc : Continuous (fun A : Matrix I I ℂ => A.adjugate i j) :=
    (continuous_id.matrix_adjugate).matrix_elem i j
  have ha : Tendsto (fun n => ‖(M n).adjugate i j‖) atTop (𝓝 ‖L.adjugate i j‖) :=
    ((hc.tendsto L).comp hm').norm
  have hk : ‖L.adjugate i j‖ < K :=
    ((norm_le_pi_norm (fun t => L.adjugate i t) j).trans
      (norm_le_pi_norm (fun r t => L.adjugate r t) i)).trans_lt (lt_add_one _)
  exact (ha.eventually (gt_mem_nhds hk)).mono fun _ h => le_of_lt h

theorem cofactor_det_bound (M : Matrix I I ℂ) (v : I → ℂ)
    {K : ℝ} (hk : 0 ≤ K) (ha : ∀ i j, ‖M.adjugate i j‖ ≤ K)
    (hv : 1 ≤ Fintype.card I * ‖v‖) :
    ‖M.det‖ ≤ ((Fintype.card I : ℝ) ^ 2 * K) * ‖M *ᵥ v‖ := by
  have h := mulVec_sup_bound M.adjugate (M *ᵥ v) hk ha
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, norm_smul] at h
  calc
    _ = ‖M.det‖ * 1 := (mul_one _).symm
    _ ≤ ‖M.det‖ * (Fintype.card I * ‖v‖) :=
      mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = Fintype.card I * (‖M.det‖ * ‖v‖) := mul_left_comm ..
    _ ≤ Fintype.card I * (Fintype.card I * (K * ‖M *ᵥ v‖)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The residual may contain an arbitrary sublinear logarithmic error. -/
theorem cofactor_exp_bound {M : ℕ → Matrix I I ℂ} {L : Matrix I I ℂ}
    {v : ℕ → I → ℂ} {N r : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hN : Tendsto N atTop atTop) (hr : r =o[atTop] N)
    (hm : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 (L i j)))
    (hv : ∀ᶠ n in atTop, 1 ≤ Fintype.card I * ‖v n‖)
    (he : ∀ᶠ n in atTop, ‖M n *ᵥ v n‖ ≤ Real.exp (-δ * N n + r n)) :
    ∀ᶠ n in atTop, ‖(M n).det‖ ≤ Real.exp (-(δ / 2) * N n) := by
  obtain ⟨K, hk, ha⟩ := bounded_cofactors hm
  let B := (Fintype.card I : ℝ) ^ 2 * K
  have hB : 0 ≤ B := by unfold B; positivity
  have hc := Real.tendsto_exp_atTop.comp (hN.const_mul_atTop (show 0 < δ / 4 by positivity))
  filter_upwards [ha, hv, he, hr.bound (show 0 < δ / 4 by positivity),
    hN.eventually (eventually_ge_atTop 0), hc.eventually (eventually_ge_atTop B)]
    with n hA hV hE hR hN' hC
  have hr' : r n ≤ δ / 4 * N n := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hN'] at hR
    exact (le_abs_self _).trans hR
  calc
    _ ≤ B * ‖M n *ᵥ v n‖ := cofactor_det_bound _ _ hk hA hV
    _ ≤ Real.exp (δ / 4 * N n) * Real.exp (-δ * N n + r n) :=
      mul_le_mul hC hE (norm_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add, Real.exp_le_exp]; linarith

end OrbitProof
