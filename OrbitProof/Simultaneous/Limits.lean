module

public import OrbitProof.Simultaneous.Diagonal
public import OrbitProof.Simultaneous.Spec

/-! Passing to the limit on the same sequence for every fixed prime set. -/

@[expose] public noncomputable section

namespace OrbitProof.Simultaneous

open Real Filter
open scoped Topology

variable {m n k₀ : ℕ}
  {A : Matrix (Fin n) (Fin m ⊕ Fin k₀) ℝ}
  {α : Fin k₀ → ℝ} {v : Fin n → ℝ}

theorem weights_limit (α : Fin k₀ → ℝ) (v : Fin n → ℝ)
    (j : (Fin m ⊕ Fin k₀) ⊕ Fin n ⊕ Fin n) :
    Tendsto (fun r => weights (inputWeights m α (width r)) (outputWeights m v (width r)) j)
      atTop (𝓝 (weights (Sum.elim (fun _ => 1) α) v j)) := by
  rcases j with (j | j) | i | i
  · exact tendsto_const_nhds
  · change Tendsto (fun r => (1 - width r) * α j) atTop (𝓝 (α j))
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub width_zero).mul_const (α j)
  · exact tendsto_const_nhds
  · change Tendsto (fun r => -((1 - width r) * v i + width r * m / n)) atTop (𝓝 (-v i))
    simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub width_zero).mul_const (v i)).add
      ((width_zero.mul_const (m : ℝ)).div_const (n : ℝ))).neg

theorem height_limit {t H : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (ht' : ∀ r, 0 < t r) (hl : ∀ r, exp ((1 - width r) * t r) ≤ H r)
    (hu : ∀ r, H r ≤ exp (t r)) :
    (∀ r, 1 < H r) ∧ Tendsto H atTop atTop ∧
    Tendsto (fun r => log (H r) / t r) atTop (𝓝 1) := by
  have hp (r) := (one_lt_exp_iff.mpr (mul_pos
    (show 0 < 1 - width r by linarith [width_half r]) (ht' r))).trans_le (hl r)
  refine ⟨hp, ?_, ?_⟩
  · have h2 : Tendsto (fun r => (1 / 2 : ℝ) * t r) atTop atTop :=
      ht.const_mul_atTop (by norm_num)
    apply tendsto_atTop_mono _ (Real.tendsto_exp_atTop.comp h2)
    intro r
    exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ≤ 1 - width r by linarith [width_half r]) (ht' r).le)).trans (hl r)
  · have h0 : Tendsto (fun r => 1 - width r) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub width_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds ?_ ?_
    · intro r
      exact (le_div_iff₀ (ht' r)).mpr
        ((le_log_iff_exp_le (zero_lt_one.trans (hp r))).mpr (hl r))
    · intro r
      rw [div_le_iff₀ (ht' r), one_mul]
      exact (log_le_iff_le_exp (zero_lt_one.trans (hp r))).mpr (hu r)

/-- Establish all normalized exponents for an arbitrary fixed prime set on
the sequence chosen using the empty set. -/
theorem factor_limits (h : Lower A) (hm : 0 < m) (hn : 0 < n)
    (hα : ∀ j, 0 < α j ∧ α j < 1) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = (m : ℝ) + ∑ j, α j)
    {t H : ℕ → ℝ} {u : ℕ → Fin m ⊕ Fin k₀ → ℤ} {p : ℕ → Fin n → ℤ}
    (ht : Tendsto t atTop atTop) (ht' : ∀ r, 0 < t r)
    (hu : ∀ r, InBox A (inputWeights m α (width r))
       (outputWeights m v (width r)) (t r) (u r) (p r))
    (hH : Tendsto (fun r => log (H r) / t r) atTop (𝓝 1))
    (S : Finset ℕ) (hS : ∀ s ∈ S, Nat.Prime s)
    (j : (Fin m ⊕ Fin k₀) ⊕ Fin n ⊕ Fin n) :
    Tendsto (fun r => log (factors A S (u r) (p r) j) / log (H r)) atTop
      (𝓝 (weights (Sum.elim (fun _ => 1) α) v j)) := by
  let z r := weights (inputWeights m α (width r)) (outputWeights m v (width r)) j
  let l r := log (factors A S (u r) (p r) j) / t r
  have hlim : Tendsto (fun r => l r - z r) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨T, _, hT⟩ := uniform h hS (half_pos hε)
    filter_upwards [ht.eventually (eventually_ge_atTop T)] with r hr
    rw [Real.dist_eq, sub_zero]
    obtain ⟨ha, hw, he⟩ := admissible hm hn hα hv hs r
    exact (hT _ _ _ _ _ hr ha hw he (hu r) j).2.trans_lt (half_lt_self hε)
  have hz : Tendsto l atTop (𝓝 (weights (Sum.elim (fun _ => 1) α) v j)) := by
    simpa only [z, sub_add_cancel, zero_add] using hlim.add (weights_limit α v j)
  have hx := hz.div hH one_ne_zero
  rw [div_one] at hx
  exact hx.congr fun r => div_div_div_cancel_right₀ (ht' r).ne' _ _

/-- Every nonzero input has only nonzero errors, by integral dilation. -/
theorem errors_positive (h : Lower A)
    {u : Fin m ⊕ Fin k₀ → ℤ} (hu : u ≠ 0) (p : Fin n → ℤ) (i : Fin n) :
    0 < |residual A u p i| := by
  obtain ⟨C, hC⟩ := lower_all h (S := ∅) (by simp) (ε := 1) zero_lt_one
  have hU := zero_lt_one.trans_le (height_one hu)
  have hl := hC u p (log (vecHeight u)) hu (exp_log hU).ge
  apply lt_of_le_of_ne (abs_nonneg _)
  intro he
  have hzero : factors A ∅ u p (.inr (.inr i)) = 0 := he.symm
  exact (exp_pos _).not_ge (hl.trans_eq (Finset.prod_eq_zero (Finset.mem_univ _) hzero))

end OrbitProof.Simultaneous
