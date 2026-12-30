module

public import Mathlib

/-!
# Structured approximation of a tuple

The distinguished inclusion into the complex numbers is part of the data.
The natural number `m` records the finite places above its prime divisors.
The choice of polynomial and the sequences of all inputs are made together.
-/

@[expose] public section

namespace OrbitProof

open Filter NumberField MvPolynomial

noncomputable section

/-- The algebraic numbers in the chosen copy of the complex field. -/
abbrev k := algebraicClosure ℚ ℂ

/-- A unit away from the prime divisors of `m`. -/
def IsAuxUnit (m : ℕ) (x : ℂ) : Prop :=
  x ≠ 0 ∧ ∃ a : ℕ, IsIntegral ℤ ((m : ℂ)^a * x) ∧ IsIntegral ℤ ((m : ℂ)^a * x⁻¹)

/-- One auxiliary column on a prescribed sequence of scales. -/
def IsAux (m : ℕ) (n : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  (∃ C : ℝ, ∀ᶠ i in atTop, IsAuxUnit m (z i) ∧ absLogHeight₁ (z i) ≤ C * n i) ∨
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, absLogHeight₁ (z i) ≤ ε * n i

variable {Y Z : Type} {K : Type} [CommSemiring K]

/-- Separate total degrees, including when a block is empty. -/
def BiBound (D U : ℕ) (p : MvPolynomial (Y ⊕ Z) K) : Prop :=
  weightedTotalDegree (Sum.elim (fun _ => 1) (fun _ => 0)) p ≤ D ∧
  weightedTotalDegree (Sum.elim (fun _ => 0) (fun _ => 1)) p ≤ U

/-- One simultaneous rational approximation of an indexed family. -/
structure Formula (K Y Z ι : Type) [CommSemiring K] where
  den : MvPolynomial (Y ⊕ Z) K
  num : ι → MvPolynomial (Y ⊕ Z) K

variable {ι : Type}

/-- The degree bounds apply to the denominator and to every numerator. -/
def Formula.Bounded (D U : ℕ) (P : Formula K Y Z ι) : Prop :=
  BiBound D U P.den ∧ ∀ i, BiBound D U (P.num i)

variable {F : IntermediateField ℚ ℂ}

/-- Evaluation uses the same input in every component. -/
def Formula.Approx (P : Formula F Y Z ι) (y : Y → F) (z : Z → F) (u : ι → ℂ)
    (δ : ℝ) : Prop :=
  let a := Sum.elim y z
  eval a P.den ≠ 0 ∧
  ∀ i, ‖(eval a (P.num i) : ℂ) / (eval a P.den : ℂ) - u i‖ ≤ δ

/-- Data chosen after fixing the precision and the height budget. -/
def Approximates (F : IntermediateField ℚ ℂ) (m : ℕ) (Y : Type) (D : ℕ)
    (C σ A : ℝ) (u : ι → ℂ) : Prop :=
  ∃ (Z T : Type) (_ : Finite Z) (_ : Finite T) (U : ℕ)
    (P : T → Formula F Y Z ι) (t : ℕ → T) (y : ℕ → Y → F) (z : ℕ → Z → F),
    (∀ j, (P j).Bounded D U) ∧
    (∀ j, IsAux m (fun i => i) (fun i => z i j)) ∧
    ∀ᶠ N in atTop, (∀ j, absLogHeight₁ (y N j : ℂ) ≤ C * σ * N) ∧
      (P (t N)).Approx (y N) (z N) u (Real.exp (-A * N))

/-- Definition 2.2. The degree and number of small-height variables are fixed
before either of the two real parameters. -/
def Admissible (u : ι → ℂ) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (_ : IsGalois ℚ F)
    (m : ℕ) (_ : 0 < m) (Y : Type) (_ : Finite Y) (D : ℕ) (C : ℝ), 0 < C ∧
    ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∀ A : ℝ, 1 ≤ A → Approximates F m Y D C σ A u

/-- The membership predicate before proving closure under the field operations. -/
def IsOrbit (x : ℂ) : Prop := Admissible (fun _ : Unit => x)

end

end OrbitProof
