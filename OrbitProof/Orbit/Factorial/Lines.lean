module

public import OrbitProof.Orbit.Factorial.Series

/-!
# No finite set of fixed exceptional lines

The rational truncations give arbitrarily small products for the two
independent forms with values q and qΛ − p.
-/

@[expose] public noncomputable section

namespace OrbitProof

open Filter

theorem factDen_gt_two (j : ℕ) : 2 < (factDen j : ℝ) := by
  rw [factDen_real]
  exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < 10)
    (le_self_pow₀ (by norm_num) (Nat.factorial_ne_zero _))

theorem factDen_atTop : Tendsto (fun j => (factDen j : ℝ)) atTop atTop := by
  have h : Tendsto Nat.factorial atTop atTop :=
    tendsto_atTop_mono Nat.self_le_factorial tendsto_id
  simp only [factDen_real]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 10)).comp h

theorem fact_residual (j : ℕ) :
    0 < (factDen j : ℝ) * factorialSeries - factNum j ∧
    (factDen j : ℝ)^j * |(factDen j : ℝ) * factorialSeries - factNum j| < 2 := by
  have hq : 0 < (factDen j : ℝ) := by exact_mod_cast factDen_pos j
  have he : (factDen j : ℝ) * factorialSeries - factNum j =
      (factDen j : ℝ) * (factorialSeries - factSum j) := by
    rw [factSum, mul_sub, mul_div_cancel₀ _ hq.ne']
  rw [he]
  have hp := mul_pos hq (factSum_error j).1
  refine ⟨hp, ?_⟩
  rw [abs_of_pos hp, ← mul_assoc, ← pow_succ, factDen_real, ← pow_mul,
    mul_comm j.factorial (j+1), ← Nat.factorial_succ, mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp (factSum_error j).2

/-- The strict estimate on the product, written with natural powers. -/
theorem fact_product_bound (j : ℕ) (hj : 0 < j) :
    0 < (factDen j : ℝ) * |(factDen j : ℝ) * factorialSeries - factNum j| ∧
    (factDen j : ℝ) * |(factDen j : ℝ) * factorialSeries - factNum j| <
      2 / (factDen j : ℝ)^(j - 1) := by
  have hq : 0 < (factDen j : ℝ) := by exact_mod_cast factDen_pos j
  refine ⟨mul_pos hq (abs_pos.mpr (fact_residual j).1.ne'), ?_⟩
  rw [lt_div_iff₀ (by positivity), mul_comm, ← mul_assoc, ← pow_succ,
    Nat.sub_add_cancel hj]
  exact (fact_residual j).2

/-- In particular the product is eventually below the inverse denominator. -/
theorem fact_product_small (j : ℕ) (hj : 3 ≤ j) :
    (factDen j : ℝ) * |(factDen j : ℝ) * factorialSeries - factNum j| <
      (factDen j : ℝ)⁻¹ := by
  have hq := factDen_gt_two j
  have hp : 0 < (factDen j : ℝ) := by linarith
  refine (fact_product_bound j (by omega)).2.trans ?_
  rw [← one_div, div_lt_div_iff₀ (by positivity) hp, one_mul]
  calc
    _ < (factDen j : ℝ)^2 := by rw [sq]; exact mul_lt_mul_of_pos_right hq hp
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

def factPair (j : ℕ) : Fin 2 → ℝ := ![↑(factDen j), ↑(factNum j)]

theorem factPair_normalized (j : ℕ) :
    (factDen j : ℝ)⁻¹ • factPair j = ![1, factSum j] := by
  have hq : (factDen j : ℝ) ≠ 0 := by exact_mod_cast (factDen_pos j).ne'
  ext i
  fin_cases i <;> simp [factPair, factSum, hq, div_eq_inv_mul]

theorem factPair_unique {S : Submodule ℝ (Fin 2 → ℝ)} (hS : S ≠ ⊤)
    {i j : ℕ} (hi : factPair i ∈ S) (hj : factPair j ∈ S) : i = j := by
  by_contra h
  have hn : factSum j - factSum i ≠ 0 :=
    sub_ne_zero.mpr (factSum_strictMono.injective.ne (Ne.symm h))
  have hu := S.smul_mem (factDen i : ℝ)⁻¹ hi
  have hv := S.smul_mem (factDen j : ℝ)⁻¹ hj
  rw [factPair_normalized] at hu hv
  apply hS
  apply top_unique
  intro v _
  let b := (v 1 - v 0 * factSum i) / (factSum j - factSum i)
  have he : v = (v 0 - b) • ![1, factSum i] + b • ![1, factSum j] := by
    ext k
    fin_cases k
    · simp
    · simp [b]
      field_simp
      ring
  rw [he]
  exact S.add_mem (S.smul_mem _ hu) (S.smul_mem _ hv)

theorem factPair_escape (L : Finset (Submodule ℝ (Fin 2 → ℝ))) (hL : ∀ S ∈ L, S ≠ ⊤) :
    ∀ᶠ j in atTop, ∀ S ∈ L, factPair j ∉ S := by
  rw [eventually_all_finset]
  intro S hS
  by_cases h : ∃ i, factPair i ∈ S
  · obtain ⟨i, hi⟩ := h
    filter_upwards [eventually_gt_atTop i] with j hj
    exact fun hv => hj.ne (factPair_unique (hL S hS) hi hv)
  · exact .of_forall fun j hj => h ⟨j, hj⟩

end OrbitProof
