module

public import Mathlib

/-! # Weighted hypotheses and simultaneous conclusions on a real chart -/

@[expose] public noncomputable section
namespace OrbitProof

open Filter Matrix
open scoped Topology

/-- Prime-to-S part, with value one at zero. -/
def out (S : Finset ℕ) (a : ℤ) : ℝ :=
  if a = 0 then 1 else (a.natAbs : ℝ) / ∏ p ∈ S, (p : ℝ) ^ (a.natAbs.factorization p)

variable {D I R F T : Type} [Fintype D] [Fintype I] [Fintype R]
    [DecidableEq D] [DecidableEq R] [Field F] [Field T]

/-- Integer sup norm, computed in the natural numbers before coercing. -/
def vecHeight (a : D → ℤ) : ℝ := ↑(Finset.univ.sup (fun j => (a j).natAbs))

def rowWeight (w : I → ℝ) (t : D → ℝ) : I ⊕ D → ℝ := Sum.elim w (fun j => 1 - t j)

def mixedRows (L : Matrix I D F) : Matrix (I ⊕ D) D F := Matrix.fromRows L 1

/-- A zero coordinate and a nonzero coordinate of bounded size both have
exponent zero. Only the former is required to vanish on the plane. -/
structure WeightData (e : F →+* ℂ) (S : Finset ℕ) (a : ℕ → D → ℤ) (a₀ : D → ℝ)
    (L : Matrix I D F) (w : I → ℝ) (t β : D → ℝ) : Prop where
  primes : ∀ p ∈ S, Nat.Prime p
  large : Tendsto (fun n => vecHeight (a n)) atTop atTop
  limit : ∀ j, Tendsto (fun n => (a n j : ℝ) / vecHeight (a n)) atTop (𝓝 (a₀ j))
  nonzero : a₀ ≠ 0
  pattern : ∀ j, (∀ n, a n j = 0) ∨ ∀ n, a n j ≠ 0
  size : ∀ j, Tendsto (fun n => Real.log ‖a n j‖ / Real.log (vecHeight (a n))) atTop (𝓝 (t j))
  outside : ∀ j, Tendsto (fun n => Real.log (out S (a n j)) / Real.log (vecHeight (a n)))
    atTop (𝓝 (β j))
  nonneg : ∀ i, 0 ≤ w i
  forms : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ‖∑ j, e (L i j) * (a n j : ℂ)‖ ≤ vecHeight (a n) ^ (1 - w i + ε)

structure LimitPlane (a : ℕ → D → ℤ) (a₀ : D → ℝ) (C : Matrix D R ℝ) : Prop where
  independent : LinearIndependent ℝ C.col
  contains : ∃ v, C *ᵥ v = a₀
  vanish : ∀ j, (∀ n, a n j = 0) → ∀ r, C j r = 0

/-- The formal restrictions of selected rows to a real plane. -/
def restrictedRows (χ : F →+* T) (ρ : ℂ →+* T) (L : Matrix I D F)
    (C : Matrix D R ℝ) (f : R ↪ I ⊕ D) : Matrix R R T :=
  ((mixedRows L).submatrix f id).map χ * C.map (fun x => ρ (x : ℂ))

def WeightInequality (χ : F →+* T) (ρ : ℂ →+* T) (L : Matrix I D F)
    (w : I → ℝ) (t β : D → ℝ) (C : Matrix D R ℝ) : Prop :=
  ∀ f : R ↪ I ⊕ D, (restrictedRows χ ρ L C f).det ≠ 0 →
    ∀ B : R ↪ D, (C.submatrix B id).det ≠ 0 →
    (∑ r, rowWeight w t (f r)) + (∑ r, (t (B r) - β (B r))) ≤ (Fintype.card R : ℝ)

/-- The positive rows contain no basis. -/
def PositiveRankLoss (χ : F →+* T) (ρ : ℂ →+* T) (L : Matrix I D F)
    (w : I → ℝ) (t : D → ℝ) (C : Matrix D R ℝ) : Prop :=
  ∀ f : R ↪ I ⊕ D, (restrictedRows χ ρ L C f).det ≠ 0 →
    ∃ r, rowWeight w t (f r) ≤ 0

/-- Both conclusions concern a single chart, chosen before either basis. -/
def WeightBound (e : F →+* ℂ) (χ : F →+* T) (ρ : ℂ →+* T) : Prop :=
  ∀ {D I : Type} [Fintype D] [Fintype I] [DecidableEq D] {S : Finset ℕ}
    {a : ℕ → D → ℤ} {a₀ : D → ℝ} {L : Matrix I D F} {w : I → ℝ} {t β : D → ℝ},
    WeightData e S a a₀ L w t β →
    ∃ (R : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R) (C : Matrix D R ℝ),
      LimitPlane a a₀ C ∧ WeightInequality χ ρ L w t β C ∧ PositiveRankLoss χ ρ L w t C

end OrbitProof
