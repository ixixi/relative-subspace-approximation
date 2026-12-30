module

public import OrbitProof.Matrix.Application
public import OrbitProof.Examples.Projection
public import OrbitProof.Examples.Pair
public import OrbitProof.Examples.RationalFamily
public import OrbitProof.Examples.Simultaneous

/-! The remainder family, the ordinary power exponent, and sharpness under ST. -/

@[expose] public noncomputable section

namespace OrbitProof

open Wr Approx

variable {Ω : IntermediateField k ℂ} {x : ℝ} {n m : ℕ}

theorem shifted_remainders (hΩ : ST Ω) (hx : (x : ℂ) ∈ composite Ω)
    (hx' : (x : ℂ) ∉ orbitField) (U : Matrix (Fin n) (Fin m) orbitField)
    (hU : ∀ i j, (U i j : ℂ).im = 0) :
    ParameterBound (algebraMap (composite Ω) ℂ) (shiftedRemainder (inComposite hx) U) :=
  (wronskian_R0 hΩ hx hx' U).parameters hΩ (shifted_real hx U hU)

theorem remainders (hΩ : ST Ω) (hx : (x : ℂ) ∈ composite Ω) (hx' : (x : ℂ) ∉ orbitField)
    (n m : ℕ) :
    ParameterBound (algebraMap (composite Ω) ℂ) (remainderMatrix n m (inComposite hx)) := by
  let U : Matrix (Fin n) (Fin m) orbitField := 0
  have hU : ∀ i j, (U i j : ℂ).im = 0 := by simp [U]
  have h : ParameterBound (algebraMap (composite Ω) ℂ) (shiftedRemainder (inComposite hx) U) :=
    shifted_remainders hΩ hx hx' U hU
  have hz : U.map (algebraMap orbitField (composite Ω)) = 0 := by ext; simp [U]
  rwa [shiftedRemainder, hz, add_zero] at h

theorem polynomial_parameters (hΩ : ST Ω) (hx : (x : ℂ) ∈ composite Ω)
    (hx' : (x : ℂ) ∉ orbitField) : RationalFamily x :=
  rational_family hx (fun n m _ _ => remainders hΩ hx hx' n m)

theorem pair_parameters (hΩ : ST Ω) (hx : (x : ℂ) ∈ composite Ω)
    (hx' : (x : ℂ) ∉ orbitField) {α β : ℝ} (hα : (α : ℂ) ∈ composite Ω)
    (hβ : (β : ℂ) ∈ composite Ω) : PairBound x α β :=
  pair_bound hx hα hβ (shift (remainders hΩ hx hx' 2 2))

theorem power_approximation (hΩ : ST Ω) (hx : (x : ℂ) ∈ composite Ω)
    (hx' : (x : ℂ) ∉ orbitField) {d : ℕ} (hd : 0 < d) : powerExponent x d = d :=
  power_of_lower hd (power_lower hx d (shift (remainders hΩ hx hx' 1 d)))

theorem optimal_powers (hΩ : ST Ω) {X : Matrix (Fin n) (Fin m) (composite Ω)}
    (hX : R0 X) (hr : ∀ i j, (X i j : ℂ).im = 0) (hn : 0 < n) (hm : 0 < m)
    {η c : ℝ} (hη : 0 < η) (hc : c < 1) (B : ℝ) :
    let Y := X.map fun t => (t : ℂ).re
    ∃ (q : Fin m → ℤ) (p : Fin n → ℤ), q ≠ 0 ∧ B ≤ vecHeight q ∧
      (∏ j, out ∅ (q j)) * (∏ i, out ∅ (p i)) * (∏ i, |error Y q p i|) <
        vecHeight q ^ ((n : ℝ) + η) ∧
      ∀ a, factor q p a ^ c * rest Y q p a < vecHeight q ^ ((n : ℝ) - (1-c)/4) :=
  optimal (shift_lower (hX.shift hΩ hr)) hn hm hη hc B

theorem auxiliary_exponent (hΩ : ST Ω) (hx : (x : ℂ) ∈ composite Ω)
    (hx' : (x : ℂ) ∉ orbitField) {c ε : ℝ} (hc0 : 0 ≤ c) (hc : c < 1)
    (hε : ε < (1-c)/3) (B : ℝ) :
    ∃ q h p : ℤ, let H := |(q : ℝ)|
      1 < H ∧ B ≤ H ∧ |(h : ℝ)| ≤ H ^ ((2:ℝ)/3) ∧
      out ∅ q * out ∅ p * out ∅ h ^ c * |x * q + x ^ 2 * h - p| < H ^ (1 - ε) :=
  auxiliary (power_lower hx 2 (shift (remainders hΩ hx hx' 1 2))) hc0 hc hε B

theorem shift_counterexample (hΩ : ST Ω) (hx : (x : ℂ) ∈ composite Ω)
    (hx' : (x : ℂ) ∉ orbitField) : ∃ b : ℝ, (b : ℂ) ∉ composite Ω ∧ BadShift x b :=
  shift_outside hx (shift (remainders hΩ hx hx' 1 1))

end OrbitProof
