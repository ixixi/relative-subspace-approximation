module

public import OrbitProof.Examples.Numerical

/-! The two-by-two example with both integer numerators and fixed shifts. -/

@[expose] public noncomputable section

namespace OrbitProof

open Wr Approx

theorem out_sign (S : Finset ℕ) (a : ℤ) : out S (-a) = out S a := by simp [out]

def PairBound (x α β : ℝ) : Prop :=
  ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∀ ε : ℝ, 0 < ε →
    ∃ T : ℝ, 1 ≤ T ∧ ∀ u v p₁ p₂ : ℤ,
      let H := max |(u : ℝ)| |(v : ℝ)|
      T ≤ H →
      H ^ (2-ε) ≤ out S u * out S v * out S p₁ * out S p₂ *
        |x ^ 2 * u + 2 * x ^ 3 * v + α - p₁| * |2 * x * u + 3 * x ^ 2 * v + β - p₂|

theorem pair_bound {Ω : IntermediateField k ℂ} {x α β : ℝ}
    (hx : (x : ℂ) ∈ composite Ω) (hα : (α : ℂ) ∈ composite Ω) (hβ : (β : ℂ) ∈ composite Ω)
    (h : ShiftBound (algebraMap (composite Ω) ℂ) (remainderMatrix 2 2 (inComposite hx))) :
    PairBound x α β := by
  intro S hs ε hε
  let b : Fin 2 → composite Ω := ![-inComposite hα, inComposite hβ]
  have he (i : Fin 2) : algebraMap (composite Ω) ℂ (b i) = Complex.ofReal (![-α,β] i) := by
    fin_cases i
    · simp [b, map_neg]; rfl
    · rfl
  obtain ⟨T,hT,ht⟩ := h b (fun i => by rw [he]; rfl) S hs ε hε
  refine ⟨T,hT,?_⟩
  intro u v p₁ p₂
  dsimp only
  intro hH
  have hv : vecHeight ![u,v] = max |(u : ℝ)| |(v : ℝ)| := height_pair _
  have h' := ht ![u,v] ![-p₁,p₂] (by rwa [hv])
  rw [hv, Fintype.card_fin, Nat.cast_ofNat, Fin.prod_univ_two, Fin.prod_univ_two,
    Fin.prod_univ_two] at h'
  simp only [Fin.sum_univ_two, remainder_embed, he, Complex.ofReal_re] at h'
  rw [two_by_two] at h'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, out_sign,
    Int.cast_neg, neg_mul] at h'
  rw [show -(x ^ 2 * (u : ℝ)) + -(2 * x ^ 3 * (v : ℝ)) + -α - -(p₁ : ℝ) =
    -(x ^ 2 * u + 2 * x ^ 3 * v + α - p₁) by ring, abs_neg] at h'
  simpa only [mul_assoc] using h'

end OrbitProof
