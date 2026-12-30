module

public import OrbitProof.Estimates.WeightSpec

/-! Quantifiers for the three forms of the product bound. -/

@[expose] public noncomputable section
namespace OrbitProof

variable {I J F : Type} [Fintype I] [Fintype J] [Field F]

/-- The small parameters and the fixed shift are chosen before the threshold. -/
def ParameterBound (e : F →+* ℂ) (X : Matrix I J F) : Prop :=
  ∀ {H : Type} [Fintype H] (Y : Matrix I H F) (b : I → F),
    (∀ i j, (e (Y i j)).im = 0) → (∀ i, (e (b i)).im = 0) →
    ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
    ∀ τ ε : ℝ, 0 < τ → τ ≤ 1 → 0 < ε →
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (q : J → ℤ) (h : H → ℤ) (p : I → ℤ),
      T ≤ vecHeight q → (∀ j, |(h j : ℝ)| ≤ vecHeight q ^ (1-τ)) →
      vecHeight q ^ ((Fintype.card I : ℝ)-ε) ≤
        (∏ j, out S (q j)) * (∏ j, out S (h j)) * (∏ i, out S (p i)) *
          ∏ i, |(∑ j, (e (X i j)).re * (q j : ℝ)) +
            (∑ j, (e (Y i j)).re * (h j : ℝ)) + (e (b i)).re - (p i : ℝ)|

def ShiftBound (e : F →+* ℂ) (X : Matrix I J F) : Prop :=
  ∀ (b : I → F), (∀ i, (e (b i)).im = 0) →
    ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∀ ε : ℝ, 0 < ε →
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (q : J → ℤ) (p : I → ℤ),
      T ≤ vecHeight q →
      vecHeight q ^ ((Fintype.card I : ℝ)-ε) ≤
        (∏ j, out S (q j)) * (∏ i, out S (p i)) *
          ∏ i, |(∑ j, (e (X i j)).re * (q j : ℝ)) + (e (b i)).re - (p i : ℝ)|

def NearestBound (e : F →+* ℂ) (X : Matrix I J F) : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∀ ε : ℝ, 0 < ε →
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (q : J → ℤ), T ≤ vecHeight q →
      vecHeight q ^ (-ε) ≤ (∏ j, out S (q j)) *
        ∏ i, |(∑ j, (e (X i j)).re * (q j : ℝ)) -
          (round (∑ j, (e (X i j)).re * (q j : ℝ)) : ℝ)|

theorem shift {e : F →+* ℂ} {X : Matrix I J F} (h : ParameterBound e X) :
    ShiftBound e X := by
  intro b hb S hS ε hε
  obtain ⟨T,hT,hq⟩ := h (H := Empty) 0 b (by simp) hb S hS 1 ε zero_lt_one le_rfl hε
  refine ⟨T,hT,fun q p h' ↦ ?_⟩
  simpa using hq q 0 p h' (by simp)

end OrbitProof
