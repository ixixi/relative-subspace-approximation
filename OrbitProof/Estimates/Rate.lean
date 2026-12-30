module

public import OrbitProof.Estimates.Outside

/-! # Rescaling the exponents by the integral time variable -/

@[expose] public noncomputable section
namespace OrbitProof

open Filter Real Finset Matrix
open scoped Topology Classical

variable {D I F : Type} [Fintype D] [Field F]
    {e : F →+* ℂ} {S : Finset ℕ} {a : ℕ → D → ℤ} {a₀ : D → ℝ}
    {L : Matrix I D F} {w : I → ℝ} {t β : D → ℝ}

def scaleNat (a : D → ℤ) := ⌈log (vecHeight a)⌉₊

theorem scaleNat_ge (a : D → ℤ) : log (vecHeight a) ≤ (scaleNat a : ℝ) :=
  Nat.le_ceil _

theorem height_exp_scale (a : D → ℤ) : vecHeight a ≤ exp (scaleNat a) := by
  by_cases h : 0 < vecHeight a
  · exact (log_le_iff_le_exp h).mp (scaleNat_ge _)
  · exact le_trans (not_lt.mp h) (exp_pos _).le

theorem norm_complex_int_le (a : D → ℤ) (j : D) : ‖(a j : ℂ)‖ ≤ vecHeight a := by
  rw [← norm_natAbs, Complex.norm_natCast, ← norm_int_natAbs]
  exact norm_le_vecHeight _ _

namespace WeightData

theorem subseq (h : WeightData e S a a₀ L w t β) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    WeightData e S (a ∘ φ) a₀ L w t β := by
  refine ⟨h.primes, h.large.comp hφ, fun j => (h.limit j).comp hφ, h.nonzero, ?_,
    fun j => (h.size j).comp hφ, fun j => (h.outside j).comp hφ,
    h.nonneg, fun i ε he => hφ.eventually (h.forms i ε he)⟩
  intro j
  exact (h.pattern j).imp (fun hz n => hz (φ n)) (fun hn n => hn (φ n))

theorem scale (h : WeightData e S a a₀ L w t β) :
    Tendsto (fun n => (scaleNat (a n) : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => scaleNat_ge _) (tendsto_log_atTop.comp h.large)

theorem scale_nat (h : WeightData e S a a₀ L w t β) :
    Tendsto (scaleNat ∘ a) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.scale.eventually (eventually_ge_atTop (b : ℝ))] with n hn
  exact (Nat.cast_le (α := ℝ)).mp hn

theorem ratio (h : WeightData e S a a₀ L w t β) :
    Tendsto (fun n => log (vecHeight (a n)) / scaleNat (a n)) atTop (𝓝 1) := by
  have hl := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_nhds.div_atTop h.scale
    (a := (1:ℝ)))
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [h.scale.eventually (eventually_gt_atTop 0),
      h.large.eventually (eventually_ge_atTop 1)] with n hn hv
    have hc : (scaleNat (a n) : ℝ) < log (vecHeight (a n)) + 1 :=
      Nat.ceil_lt_add_one (log_nonneg hv)
    change 1 - 1 / (scaleNat (a n) : ℝ) ≤ _
    rw [← div_self hn.ne', ← sub_div, div_le_div_iff_of_pos_right hn, div_self hn.ne']; linarith
  · filter_upwards [h.scale.eventually (eventually_gt_atTop 0)] with n hn
    exact (div_le_one hn).mpr (scaleNat_ge _)

theorem rescale (h : WeightData e S a a₀ L w t β) {x : ℕ → ℝ} {u : ℝ}
    (hx : Tendsto (fun n => x n / log (vecHeight (a n))) atTop (𝓝 u)) :
    Tendsto (fun n => x n / scaleNat (a n)) atTop (𝓝 u) := by
  have he := hx.mul h.ratio
  rw [mul_one] at he
  refine he.congr' ?_
  filter_upwards [h.large.eventually (eventually_gt_atTop 1)] with n hn
  exact div_mul_div_cancel₀ (log_pos hn).ne'

theorem mixed [DecidableEq D] (h : WeightData e S a a₀ L w t β) (i : I ⊕ D)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop,
    ‖∑ j, e (mixedRows L i j) * (a n j : ℂ)‖ ≤
      exp ((1 - rowWeight w t i + ε) * scaleNat (a n)) := by
  cases i with
  | inl i =>
    have ht := h.ratio.const_mul (1 - w i + ε / 2)
    rw [mul_one] at ht
    filter_upwards [ht.eventually (gt_mem_nhds (show 1 - w i + ε / 2 < 1 - w i + ε by
        linarith)), h.forms i (ε/2) (by positivity), h.scale.eventually (eventually_gt_atTop 0),
        h.large.eventually (eventually_gt_atTop 0)] with n ht' hrow hN hH
    refine hrow.trans ?_
    rw [Real.rpow_def_of_pos hH, exp_le_exp, mul_comm]
    exact ((div_lt_iff₀ hN).mp (by rw [mul_div_assoc]; exact ht')).le
  | inr j =>
    have ht := h.rescale (x := fun n => log ‖a n j‖) (h.size j)
    filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right (t j) he)),
        h.scale.eventually (eventually_gt_atTop 0)] with n ht' hN
    simp [mixedRows, Matrix.one_apply, rowWeight, sub_sub_cancel]
    by_cases hz : a n j = 0
    · simp [hz]; exact (exp_pos _).le
    have hl := (div_lt_iff₀ hN).mp ht'
    rw [Int.norm_eq_abs] at hl
    exact ((log_lt_iff_lt_exp (by positivity)).mp hl).le

end WeightData
end OrbitProof
