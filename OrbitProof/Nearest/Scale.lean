module

public import OrbitProof.Matrix.Encode
public import OrbitProof.Nearest.Restriction

/-!
# Comparing the two heights for nearest integers
-/

@[expose] public noncomputable section

namespace OrbitProof.Nearest

open Products Matrix Real Finset

variable {I J F : Type} [Fintype I] [Fintype J] [Field F]

def value (e : F →+* ℂ) (X : Matrix I J F) (q : J → ℤ) (i : I) : ℝ :=
  ∑ j, (e (X i j)).re * (q j : ℝ)

def point (e : F →+* ℂ) (X : Matrix I J F) (q : J → ℤ) : J ⊕ I → ℤ :=
  Sum.elim q (fun i => round (value e X q i))

def constant (e : F →+* ℂ) (X : Matrix I J F) : ℝ :=
  1 + ∑ i, ∑ j, |(e (X i j)).re|

variable {e : F →+* ℂ} {X : Matrix I J F} {q : J → ℤ}

theorem point_error [DecidableEq I] (hx : ∀ i j, (e (X i j)).im = 0)
    (q : J → ℤ) (i : I) :
    err e (fromCols X (-1)) (point e X q) i =
      |value e X q i - (round (value e X q i) : ℝ)| := by
  have hr (j : J) : e (X i j) = ((e (X i j)).re : ℂ) := by
    apply Complex.ext <;> simp [hx]
  have he : (∑ j, e (X i j) * (q j : ℂ)) = (value e X q i : ℂ) := by
    rw [value, Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_intCast, ← hr]
  have he' : (∑ j, e (fromCols X (-1 : Matrix I I F) i j) * (point e X q j : ℂ)) =
      (value e X q i : ℂ) - (round (value e X q i) : ℂ) := by
    simp [Fintype.sum_sum_type, point, one_apply, apply_ite e, he, sub_eq_add_neg]
  rw [err, he', ← Complex.ofReal_intCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem constant_ge (e : F →+* ℂ) (X : Matrix I J F) : 1 ≤ constant e X := by
  unfold constant
  exact le_add_of_nonneg_right (by positivity)

theorem point_lower (e : F →+* ℂ) (X : Matrix I J F) (q : J → ℤ) :
    vecHeight q ≤ vecHeight (point e X q) := by
  apply height_le (by unfold vecHeight; positivity)
  intro j
  simpa [point, Int.norm_eq_abs] using norm_le_vecHeight (point e X q) (.inl j)

theorem point_upper (e : F →+* ℂ) (X : Matrix I J F) (h : 1 ≤ vecHeight q) :
    vecHeight (point e X q) ≤ constant e X * vecHeight q := by
  have h0 := zero_le_one.trans h
  have hb := constant_ge e X
  have hq (j : J) : |(q j : ℝ)| ≤ vecHeight q := by
    simpa [Int.norm_eq_abs] using norm_le_vecHeight q j
  apply height_le (mul_nonneg (zero_le_one.trans hb) h0)
  rintro (j | i)
  · exact (hq j).trans (le_mul_of_one_le_left h0 hb)
  have hv : |value e X q i| ≤ (∑ j, |(e (X i j)).re|) * vecHeight q := by
    rw [value, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hq j) (abs_nonneg _)
  have hi : (∑ j, |(e (X i j)).re|) ≤ ∑ u, ∑ j, |(e (X u j)).re| :=
    single_le_sum (f := fun u => ∑ j, |(e (X u j)).re|) (fun _ _ => by positivity)
      (mem_univ i)
  have hv' := hv.trans (mul_le_mul_of_nonneg_right hi h0)
  change |(round (value e X q i) : ℝ)| ≤ _
  rw [constant, add_mul, one_mul]
  have ht := abs_sub_abs_le_abs_sub (round (value e X q i) : ℝ) (value e X q i)
  rw [abs_sub_comm] at ht
  linarith [abs_sub_round (value e X q i)]

theorem large_coordinate (e : F →+* ℂ) (X : Matrix I J F) (h : 1 ≤ vecHeight q) :
    ∃ d ∈ qSet J I, (constant e X)⁻¹ ≤
      |(point e X q d : ℝ) / vecHeight (point e X q)| := by
  obtain ⟨j, hj⟩ := height_eq (zero_lt_one.trans_le h)
  have hc := zero_lt_one.trans_le (constant_ge e X)
  have ha := zero_lt_one.trans_le (h.trans (point_lower e X q))
  refine ⟨.inl j, by simp [qSet], ?_⟩
  change _ ≤ |(q j : ℝ) / vecHeight (point e X q)|
  rw [abs_div, abs_of_pos ha, hj, inv_le_iff_one_le_mul₀ hc, mul_comm, ← mul_div_assoc, one_le_div ha]
  exact point_upper e X h

/-- Absorb the fixed height ratio by halving the violating exponent. -/
theorem scale_power {H A c ε : ℝ} (hε : 0 < ε) (h : 1 ≤ H) (hc : c ≤ H)
    (ha : H ≤ A) (ha' : A ≤ c * H) :
    H ^ (-ε) ≤ A ^ (-(min ε 1 / 2)) := by
  have hA := zero_lt_one.trans_le (h.trans ha)
  have h2 : A ≤ H ^ (2 : ℝ) := by
    rw [rpow_two, sq]
    exact ha'.trans (mul_le_mul_of_nonneg_right hc (zero_le_one.trans h))
  refine le_trans ?_ (rpow_le_rpow_of_nonpos hA h2 (neg_nonpos.mpr (by positivity)))
  rw [← rpow_mul (zero_le_one.trans h)]
  exact rpow_le_rpow_of_exponent_le h (by linarith [min_le_left ε (1 : ℝ)])

end OrbitProof.Nearest
