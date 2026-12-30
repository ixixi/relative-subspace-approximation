module

public import Mathlib

/-!
Independent comparison target for the explicit specialization in Paper I.
The sole placeholder here belongs only to the Challenge.
-/

public section

namespace OrbitReview

theorem wronskian_perturbed :
    let x : ℝ := Real.pi + ∑' j : ℕ, ((10 : ℝ) ^ (Nat.factorial (j + 1)))⁻¹
    ∀ (n m k : ℕ), 1 ≤ n → 1 ≤ m →
    ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) →
    ∀ (Y : Fin n → Fin k → Polynomial ℚ) (b : Fin n → Polynomial ℚ),
    ∀ τ ε : ℝ, 0 < τ → τ ≤ 1 → 0 < ε →
      let eval : Polynomial ℚ → ℝ :=
        fun f => Polynomial.eval₂ (algebraMap ℚ ℝ) x f
      let out : ℤ → ℝ := fun a =>
        if a = 0 then 1 else
        (a.natAbs : ℝ) / ∏ p ∈ S, (p : ℝ) ^ (a.natAbs.factorization p)
      let X : Fin n → Fin m → ℝ := fun i j =>
        ∑ l ∈ Finset.range n,
          (↑(Nat.choose (n + j.val) l) : ℝ) *
          (↑(Nat.choose l i.val) : ℝ) *
          (-1 : ℝ) ^ (l - i.val) * x ^ (n + j.val - i.val)
      ∃ T : ℝ, 1 ≤ T ∧
        ∀ (q : Fin m → ℤ) (h : Fin k → ℤ) (p : Fin n → ℤ),
          let H : ℝ := ↑(Finset.univ.sup (fun j => (q j).natAbs))
          T ≤ H →
          (∀ j, |(h j : ℝ)| ≤ H ^ (1 - τ)) →
          H ^ ((n : ℝ) - ε) ≤
            (∏ j, out (q j)) * (∏ j, out (h j)) * (∏ i, out (p i)) *
            ∏ i, |(∑ j, X i j * (q j : ℝ)) +
                    (∑ j, eval (Y i j) * (h j : ℝ)) +
                    eval (b i) - (p i : ℝ)| := by
  sorry

end OrbitReview
