module

public import OrbitProof.Examples.Numerical

/-! Numerical form of the bounds for rational polynomials in the argument. -/

@[expose] public noncomputable section

namespace OrbitProof

open Wr Polynomial

variable {Ω : IntermediateField k ℂ} {x : ℝ}

theorem polynomial_embed (hx : (x : ℂ) ∈ composite Ω) (f : ℚ[X]) :
    algebraMap (composite Ω) ℂ (f.eval₂ (algebraMap ℚ (composite Ω)) (inComposite hx)) =
      Complex.ofReal (f.eval₂ (algebraMap ℚ ℝ) x) := by
  change _ = (algebraMap ℝ ℂ) _
  rw [hom_eval₂, hom_eval₂]
  congr 1

def RationalFamily (x : ℝ) : Prop :=
  ∀ (n m k : ℕ), 1 ≤ n → 1 ≤ m →
  ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
  ∀ (Y : Fin n → Fin k → Polynomial ℚ) (b : Fin n → Polynomial ℚ),
  ∀ τ ε : ℝ, 0 < τ → τ ≤ 1 → 0 < ε →
    let eval : Polynomial ℚ → ℝ := fun f => Polynomial.eval₂ (algebraMap ℚ ℝ) x f
    ∃ T : ℝ, 1 ≤ T ∧
      ∀ (q : Fin m → ℤ) (h : Fin k → ℤ) (p : Fin n → ℤ),
        let H := vecHeight q
        T ≤ H →
        (∀ j, |(h j : ℝ)| ≤ H ^ (1 - τ)) →
        H ^ ((n : ℝ) - ε) ≤
          (∏ j, out S (q j)) * (∏ j, out S (h j)) * (∏ i, out S (p i)) *
          ∏ i, |(∑ j, remainderMatrix n m x i j * (q j : ℝ)) +
                  (∑ j, eval (Y i j) * (h j : ℝ)) +
                  eval (b i) - (p i : ℝ)|

theorem rational_family (hx : (x : ℂ) ∈ composite Ω)
    (h : ∀ (n m : ℕ), 0 < n → 0 < m → ParameterBound (algebraMap (composite Ω) ℂ)
      (remainderMatrix n m (inComposite hx))) :
    RationalFamily x := by
  intro n m k hn hm S hs Y b τ ε hτ hτ' hε
  let f (g : ℚ[X]) := g.eval₂ (algebraMap ℚ (composite Ω)) (inComposite hx)
  let V : Matrix (Fin n) (Fin k) (composite Ω) := Matrix.of fun i j => f (Y i j)
  let w (i : Fin n) := f (b i)
  have hV (i : Fin n) (j : Fin k) : (algebraMap (composite Ω) ℂ (V i j)).im = 0 := by
    simp only [V, Matrix.of_apply, f, polynomial_embed, Complex.ofReal_im]
  have hw (i : Fin n) : (algebraMap (composite Ω) ℂ (w i)).im = 0 := by
    simp only [w, f, polynomial_embed, Complex.ofReal_im]
  obtain ⟨T,hT,ht⟩ := h n m hn hm V w hV hw S hs τ ε hτ hτ' hε
  refine ⟨T,hT,fun q u p hq hu => ?_⟩
  simpa only [Fintype.card_fin, V, w, Matrix.of_apply, f, polynomial_embed, remainder_embed,
    Complex.ofReal_re] using ht q u p hq hu

end OrbitProof
