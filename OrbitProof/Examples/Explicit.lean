module

public import OrbitProof.Examples.Argument
public import OrbitProof.Examples.Applications

/-! The explicit specializations at pi plus the decimal factorial series. -/

public section

namespace OrbitProof

open OAI.NumberTheory.Transcendence

/-- The two-by-two product in the introduction. -/
theorem explicit_pair :
    ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∀ ε : ℝ, 0 < ε →
    ∃ T : ℝ, 1 ≤ T ∧ ∀ u v p₁ p₂ : ℤ,
      let x := explicitArgument
      let H := max |(u : ℝ)| |(v : ℝ)|
      T ≤ H →
      H ^ (2-ε) ≤ out S u * out S v * out S p₁ * out S p₂ *
        |x ^ 2 * u + 2 * x ^ 3 * v - p₁| * |2 * x * u + 3 * x ^ 2 * v - p₂| := by
  have hz : Complex.ofReal 0 ∈ composite Curves.periodField := by simp
  simpa only [PairBound, add_zero] using
    pair_parameters periodST explicit_mem explicit_outside hz hz

/-- All dimensions, arbitrary rational polynomial parameters and shifts. -/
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
                    eval (b i) - (p i : ℝ)| :=
  polynomial_parameters periodST explicit_mem explicit_outside

end OrbitProof
