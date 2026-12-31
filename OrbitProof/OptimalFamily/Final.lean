module

public import OrbitProof.OptimalFamily.Remainder
public import OrbitProof.OptimalFamily.Sharp
public import OrbitProof.Simultaneous.Final

/-! Simultaneous optimality for the enlarged remainder matrix. -/

public section

namespace OrbitProof

variable {Ω : IntermediateField k ℂ} {x : ℝ} {n m k₀ : ℕ}

/-- The two blocks are taken from a single, possibly shifted, remainder matrix. -/
theorem familyRemainder_optimal (hΩ : ST Ω) (hx : (x : ℂ) ∈ composite Ω)
    (hx' : (x : ℂ) ∉ orbitField) (U : Matrix (Fin n) (Fin (m + k₀)) orbitField)
    (hU : ∀ i j, (U i j : ℂ).im = 0)
    (hm : 0 < m) (hn : 0 < n) (α : Fin k₀ → ℝ) (v : Fin n → ℝ)
    (hα : ∀ j, 0 < α j ∧ α j < 1) (hv : ∀ i, 0 ≤ v i)
    (hs : ∑ i, v i = m + ∑ j, α j) :
    Simultaneous.Optimal ((familyRemainder hx U).map fun z => (z : ℂ).re) α v :=
  R0.simultaneousOptimal hΩ (familyRemainder_R0 hΩ hx hx' U)
    (familyRemainder_real hx U hU) hm hn α v hα hv hs

/-- A single explicit matrix for each size, chosen before the weights, has
the uniform lower bound on its principal block and realizes every admissible
set of exponents on the two blocks together. -/
theorem explicitFamily_optimal (n m k₀ : ℕ) (hm : 0 < m) (hn : 0 < n) :
    let A := familyRemainder (n := n) (m := m) (k₀ := k₀) explicit_mem 0
    ParameterBound (composite OAI.NumberTheory.Transcendence.Curves.periodField).val.toRingHom
        (A.submatrix id Sum.inl) ∧
      ∀ (α : Fin k₀ → ℝ) (v : Fin n → ℝ), (∀ j, 0 < α j ∧ α j < 1) →
        (∀ i, 0 ≤ v i) → (∑ i, v i = m + ∑ j, α j) →
        Simultaneous.Optimal (A.map fun z => (z : ℂ).re) α v := by
  intro A
  obtain ⟨_, _, _, hb⟩ := explicitFamily n m k₀
  refine ⟨hb, ?_⟩
  exact familyRemainder_optimal periodST explicit_mem explicit_outside 0 (by simp) hm hn

/-- For a common size restriction, divide the total weight equally among
the rows. This gives witnesses for every interior value of the parameter. -/
theorem explicitFamily_uniform (n m k₀ : ℕ) (hm : 0 < m) (hn : 0 < n)
    (τ : ℝ) (ht : 0 < τ) (ht' : τ < 1) :
    let A := familyRemainder (n := n) (m := m) (k₀ := k₀) explicit_mem 0
    let α := fun _ : Fin k₀ => 1 - τ
    let v := fun _ : Fin n => ((m : ℝ) + k₀ * (1 - τ)) / n
    (∀ j, 0 < α j) ∧ (∑ i, v i = m + ∑ j, α j) ∧
      Simultaneous.Optimal (A.map fun z => (z : ℂ).re) α v := by
  intro A α v
  have ha (j : Fin k₀) : 0 < α j := sub_pos.mpr ht'
  have hv (i : Fin n) : 0 ≤ v i :=
    div_nonneg (add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ht'.le))) (Nat.cast_nonneg _)
  have hs : ∑ i, v i = m + ∑ j, α j := by
    simp only [v, α, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ _ (by positivity)
  exact ⟨ha, hs, (explicitFamily_optimal n m k₀ hm hn).2 α v
    (fun j => ⟨ha j, sub_lt_self _ ht⟩) hv hs⟩

end OrbitProof
