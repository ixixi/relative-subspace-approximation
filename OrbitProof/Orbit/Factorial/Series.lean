module

public import OrbitProof.Orbit.Field
public import OrbitProof.Input.Height

/-!
# The decimal factorial series and its rational truncations

The series starts at the positive integer 1. The auxiliary series in Mathlib
also contains the term indexed by 0, which we remove explicitly.
-/

@[expose] public noncomputable section

namespace OrbitProof

open LiouvilleNumber NumberField
open OAI.NumberTheory.Transcendence.Arith

def factorialSeries : ℝ := ∑' j : ℕ, ((10 : ℝ) ^ (Nat.factorial (j + 1)))⁻¹

def factDen (j : ℕ) : ℕ := 10 ^ j.factorial

def factNum (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, 10 ^ (j.factorial - (i+1).factorial)

def factSum (j : ℕ) : ℝ := (factNum j : ℝ) / factDen j

theorem factDen_pos (j : ℕ) : 0 < factDen j := by unfold factDen; positivity

theorem factDen_real (j : ℕ) : (factDen j : ℝ) = 10 ^ j.factorial := by
  simp [factDen]

theorem factSum_eq (j : ℕ) :
    factSum j = ∑ i ∈ Finset.range j, ((10 : ℝ)^((i+1).factorial))⁻¹ := by
  rw [factSum, factNum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [factDen_real, Nat.cast_pow, Nat.cast_ofNat, ← one_div, div_eq_div_iff]
  · rw [← pow_add, Nat.sub_add_cancel (Nat.factorial_le (Finset.mem_range.mp hi)), one_mul]
  all_goals positivity

theorem factSum_succ (j : ℕ) :
    factSum (j+1) = factSum j + ((10 : ℝ)^((j+1).factorial))⁻¹ := by
  rw [factSum_eq, factSum_eq, Finset.sum_range_succ]

theorem factSum_strictMono : StrictMono factSum := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [factSum_succ]
  exact lt_add_of_pos_right _ (by positivity)

theorem factorialSeries_add : factorialSeries + 1 / 10 = liouvilleNumber 10 := by
  have h := (LiouvilleNumber.summable (show (1 : ℝ) < 10 by norm_num)).tsum_eq_zero_add
  symm
  simpa [liouvilleNumber, factorialSeries, one_div, add_comm] using h

theorem factorialSeries_transcendental : Transcendental ℚ factorialSeries := by
  intro h
  have ht : Transcendental ℤ (liouvilleNumber 10) := by
    simpa using transcendental_liouvilleNumber (m := 10) (by decide)
  apply ht
  rw [← factorialSeries_add]
  have ha : IsAlgebraic ℚ (1 / 10 : ℝ) := by
    simpa using (isAlgebraic_algebraMap (A := ℝ) (1 / 10 : ℚ))
  exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 (h.add ha)

theorem factSum_remainder (j : ℕ) :
    factSum j + remainder 10 j = factorialSeries := by
  have h := partialSum_add_remainder (show (1 : ℝ) < 10 by norm_num) j
  rw [partialSum, Finset.sum_range_succ', ← factorialSeries_add] at h
  simp only [Nat.factorial_zero, pow_one, one_div] at h
  rw [factSum_eq]
  linarith

theorem factSum_error (j : ℕ) :
    0 < factorialSeries - factSum j ∧
    factorialSeries - factSum j < 2 / (10 : ℝ)^((j+1).factorial) := by
  rw [← factSum_remainder j, add_sub_cancel_left]
  refine ⟨remainder_pos (by norm_num) _, (remainder_lt' j (by norm_num)).trans_le ?_⟩
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem factorialSeries_lt_one : factorialSeries < 1 := by
  have h := (factSum_error 0).2
  norm_num [factSum_eq] at h
  linarith

theorem factNum_le (j : ℕ) : factNum j ≤ factDen j := by
  have h := (sub_pos.mp (factSum_error j).1).trans factorialSeries_lt_one
  rw [factSum, div_lt_one (by exact_mod_cast factDen_pos j)] at h
  exact_mod_cast h.le

/-- The fraction need not be reduced to bound its height. -/
theorem decimal_height (p q : ℕ) (hq : 0 < q) (hle : p ≤ q) :
    absLogHeight₁ ((p : ℂ) / q) ≤ Real.log q := by
  let r := (p : ℚ) / q
  have hr : algebraMap ℚ ℂ r = (p : ℂ) / q := by simp [r]
  have hd : r.den ∣ q := by
    have h := Rat.den_dvd (↑p) (↑q)
    simpa [r, Rat.divInt_eq_div, Int.natCast_dvd_natCast] using h
  have hp : r.num.natAbs ≤ q := by
    by_cases h0 : p = 0
    · simp [r, h0]
    have h := Rat.num_dvd (p : ℤ) (b := (q : ℤ)) (by omega)
    have h' : r.num.natAbs ∣ p := by
      simpa [r, Rat.divInt_eq_div] using Int.natAbs_dvd_natAbs.mpr h
    exact (Nat.le_of_dvd (by omega) h').trans hle
  rw [← hr, absLogHeight_eq _ (isIntegral_algebraMap), height_map, height_eq,
    Module.finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]
  exact Real.log_le_log (by exact_mod_cast lt_of_lt_of_le r.den_pos (le_max_right _ _))
    (by exact_mod_cast max_le hp (Nat.le_of_dvd hq hd))

theorem factSum_height (j : ℕ) :
    absLogHeight₁ (factSum j : ℂ) ≤ (j.factorial : ℝ) * Real.log 10 := by
  have h := decimal_height _ _ (factDen_pos j) (factNum_le j)
  rw [factDen_real, Real.log_pow] at h
  simpa [factSum] using h

end OrbitProof
