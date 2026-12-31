module

public import OrbitProof.Simultaneous.Bounds

/-! One sequence with the auxiliary bounds measured using the actual main height. -/

@[expose] public noncomputable section

namespace OrbitProof.Simultaneous

open Real Finset Filter
open scoped Topology

variable {m n k₀ : ℕ}

def inputWeights (m : ℕ) (α : Fin k₀ → ℝ) (δ : ℝ) : Fin m ⊕ Fin k₀ → ℝ :=
  Sum.elim (fun _ => 1) (fun j => (1 - δ) * α j)

def outputWeights (m : ℕ) (v : Fin n → ℝ) (δ : ℝ) (i : Fin n) : ℝ :=
  (1 - δ) * v i + δ * m / n

def width (r : ℕ) : ℝ := 1 / (r + 2 : ℝ)

theorem width_pos (r : ℕ) : 0 < width r := by unfold width; positivity

theorem width_half (r : ℕ) : width r ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) (by simp)

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  have ht : Tendsto (fun r : ℕ => (r : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (f := fun r : ℕ => (r : ℝ)) (fun _ => by simp) tendsto_natCast_atTop_atTop
  unfold width
  simpa only [one_div, Pi.inv_def] using ht.inv_tendsto_atTop

variable {A : Matrix (Fin n) (Fin m ⊕ Fin k₀) ℝ}
  {α : Fin k₀ → ℝ} {v : Fin n → ℝ}

theorem admissible (hm : 0 < m) (hn : 0 < n)
    (hα : ∀ j, 0 < α j ∧ α j < 1) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = (m : ℝ) + ∑ j, α j) (r : ℕ) :
    (∀ j, 0 ≤ inputWeights m α (width r) j ∧ inputWeights m α (width r) j ≤ 1) ∧
    (∀ i, 0 ≤ outputWeights m v (width r) i) ∧
    (∑ j, inputWeights m α (width r) j = ∑ i, outputWeights m v (width r) i) := by
  have hd := width_pos r
  have h1 : 0 ≤ 1 - width r := by linarith [width_half r]
  refine ⟨?_, ?_, ?_⟩
  · rintro (j | j)
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨mul_nonneg h1 (hα j).1.le,
        (mul_le_of_le_one_left (hα j).1.le (by linarith : 1 - width r ≤ 1)).trans (hα j).2.le⟩
  · intro i
    exact add_nonneg (mul_nonneg h1 (hv i)) (by positivity)
  · simp only [inputWeights, outputWeights, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← mul_sum, hs]
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- A main coordinate at nearly full scale forces the auxiliary bounds and
identifies the height of the combined input with that of the main block. -/
theorem height_control (hα : ∀ j, 0 < α j ∧ α j < 1)
    {r : ℕ} {t : ℝ} {u : Fin m ⊕ Fin k₀ → ℤ} {p : Fin n → ℤ}
    (ht : 0 < t) (hu : InBox A (inputWeights m α (width r))
      (outputWeights m v (width r)) t u p)
    (j : Fin m) (hj : |log (out ∅ (u (.inl j))) / t - 1| ≤ width r) :
    let H := vecHeight (fun l => u (.inl l))
    exp ((1 - width r) * t) ≤ H ∧ H ≤ exp t ∧
    (∀ l, |(u (.inr l) : ℝ)| ≤ H ^ α l) ∧ vecHeight u = H := by
  intro H
  have hw := width_half r
  have hd := width_pos r
  have h1 : 0 < 1 - width r := by linarith
  have hE : 1 < exp ((1 - width r) * t) := one_lt_exp_iff.mpr (mul_pos h1 ht)
  have hl : exp ((1 - width r) * t) ≤ out ∅ (u (.inl j)) := by
    apply (le_log_iff_exp_le (zero_lt_one.trans_le (out_ge_one _ _))).mp
    apply (le_div_iff₀ ht).mp
    linarith [(abs_le.mp hj).1]
  have hn : u (.inl j) ≠ 0 := by
    intro he
    have := hE.trans_le hl
    simp [he, out] at this
  have hH : exp ((1 - width r) * t) ≤ H :=
    hl.trans ((out_le ∅ hn).trans (norm_le_vecHeight (fun l => u (.inl l)) j))
  have hH1 := hE.trans_le hH
  have hp := zero_lt_one.trans hH1
  have hmain (l : Fin m) : |(u (.inl l) : ℝ)| ≤ exp t := by
    simpa [inputWeights] using hu.2.1 (.inl l)
  have haux (l : Fin k₀) : |(u (.inr l) : ℝ)| ≤ H ^ α l := by
    refine (hu.2.1 (.inr l)).trans ?_
    rw [rpow_def_of_pos hp, exp_le_exp]
    have hlog := (le_log_iff_exp_le hp).mpr hH
    simp only [inputWeights, Sum.elim_inr]
    linarith [mul_le_mul_of_nonneg_right hlog (hα l).1.le]
  refine ⟨hH, Products.height_le (exp_pos _).le hmain, haux, le_antisymm ?_ ?_⟩
  · apply Products.height_le hp.le
    rintro (l | l)
    · rw [← Int.norm_eq_abs]
      exact norm_le_vecHeight (fun l => u (.inl l)) l
    · exact (haux l).trans (rpow_le_self_of_one_le hH1.le (hα l).2.le)
  · apply Products.height_le (Nat.cast_nonneg _)
    intro l
    rw [← Int.norm_eq_abs]
    exact norm_le_vecHeight u (.inl l)

theorem diagonal (h : Lower A) (hm : 0 < m) (hn : 0 < n)
    (hα : ∀ j, 0 < α j ∧ α j < 1) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = (m : ℝ) + ∑ j, α j) :
    ∃ (t : ℕ → ℝ) (u : ℕ → Fin m ⊕ Fin k₀ → ℤ) (p : ℕ → Fin n → ℤ),
      ∀ r, let H := vecHeight (fun j => u r (.inl j))
           (r : ℝ) + 2 ≤ t r ∧
           InBox A (inputWeights m α (width r)) (outputWeights m v (width r)) (t r) (u r) (p r) ∧
           exp ((1 - width r) * t r) ≤ H ∧ H ≤ exp (t r) ∧
           (∀ j, |(u r (.inr j) : ℝ)| ≤ H ^ α j) ∧ vecHeight (u r) = H := by
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  suffices ∀ r : ℕ, ∃ t u p,
      (r : ℝ) + 2 ≤ t ∧ InBox A (inputWeights m α (width r)) (outputWeights m v (width r)) t u p ∧
      (let H := vecHeight (fun j => u (.inl j))
       exp ((1 - width r) * t) ≤ H ∧ H ≤ exp t ∧
       (∀ j, |(u (.inr j) : ℝ)| ≤ H ^ α j) ∧ vecHeight u = H) by
    choose t u p hp using this
    exact ⟨t, u, p, hp⟩
  intro r
  obtain ⟨T, hT, hb⟩ := uniform h (S := ∅) (by simp) (width_pos r)
  let t := max T (r + 2 : ℝ)
  have ht := hT.trans_le (le_max_left T (r + 2 : ℝ))
  obtain ⟨ha, hw, he⟩ := admissible hm hn hα hv hs r
  obtain ⟨u, p, hu⟩ := weighted_box A hw he ht.le
  have hopt := hb t _ _ u p (le_max_left ..) ha hw he hu
  exact ⟨t, u, p, le_max_right .., hu,
    height_control hα ht hu ⟨0, hm⟩ (hopt (.inl (.inl ⟨0, hm⟩))).2⟩

end OrbitProof.Simultaneous
