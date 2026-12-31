module

public import OrbitProof.Matrix.Application
public import OrbitProof.Matrix.Transfer

/-!
# A single test on real planes suffices

First pass the square determinant test to each row restriction, adjoining
the missing numerator axes. Then vary the dimension over the real numbers.
-/

@[expose] public noncomputable section

namespace OrbitProof
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 650000

open Matrix Products
local instance (priority := high) instFormalPlanes (Ω : IntermediateField k ℂ) : Field (FormalField Ω) :=
  FractionRing.field _

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {Ω : IntermediateField k ℂ} {X : Matrix I J (composite Ω)}

/-- The formal square test, with real entries on the right. -/
def FR (hΩ : Ω.LinearDisjoint orbitField) (X : Matrix I J (composite Ω)) : Prop :=
  ∀ C : Matrix (J ⊕ I) I ℝ, LinearIndependent ℝ C.col →
    ((errorMatrix X).map (sharp hΩ) * C.map (onReal (rightScalar Ω))).det ≠ 0

/-- The numerical determinant test restricted to the real elements of the
algebraic closure of the perturbation field. -/
def R0Real (X : Matrix I J (composite Ω)) : Prop :=
  ∀ C : Matrix (J ⊕ I) I orbitClosure, (∀ i j, (C i j : ℂ).im = 0) →
    LinearIndependent orbitClosure C.col →
      ((errorMatrix X).map (fun x => (x : ℂ)) * C.map (fun x => (x : ℂ))).det ≠ 0

theorem R0.real (hr : R0 X) : R0Real X := fun C _ hC => hr C hC

theorem R0.fr (hΩ : Ω.LinearDisjoint orbitField) (hr : R0 X) : FR hΩ X :=
  fun _C hC => hr.formal hΩ _ (col_map Complex.ofRealHom hC)

section

variable {hΩ : Ω.LinearDisjoint orbitField}


omit [Fintype I] [Fintype J] in
private theorem formal_error (hΩ : Ω.LinearDisjoint orbitField) (X : Matrix I J (composite Ω)) :
    (errorMatrix X).map (sharp hΩ) = fromCols (X.map (sharp hΩ)) (-1) := by
  ext i (j|j)
  · rfl
  · simp [errorMatrix, Matrix.one_apply, apply_ite (sharp hΩ)]

theorem FR.rows (hr : FR hΩ X) (s : Finset I) :
    FR hΩ (X.submatrix (fun i : s => i.val) id) := by
  intro C hC
  rw [formal_error]
  let e : s ⊕ {i // i ∉ s} ≃ I := Equiv.sumCompl (fun i => i ∈ s)
  exact test_rows e (X.map (sharp hΩ)) (onReal (rightScalar Ω))
    (fun B hb => by have h := hr B hb; rw [formal_error] at h; exact h) C hC

theorem FR.rank (hr : FR hΩ X) : FormalRank (sharp hΩ) (rightScalar Ω) X := by
  intro R _ _ C hC
  exact rank_on_planes ((errorMatrix X).map (sharp hΩ)) (onReal (rightScalar Ω))
    (by rw [Fintype.card_sum]; exact Nat.le_add_left _ _) hr C hC

theorem FR.allRanks (hr : FR hΩ X) : AllRanks (sharp hΩ) (rightScalar Ω) X :=
  ⟨hr.rank, fun s => (hr.rows s).rank⟩

end

/-- The uniform product bound for all integer numerators and small parameters
requires only the real formal square test. -/
theorem FR.parameters (hΩ : ST Ω) (hr : FR (separation hΩ) X)
    (hx : ∀ i j, (X i j : ℂ).im = 0) :
    ParameterBound (composite Ω).val.toRingHom X :=
  params (weightAndRank hΩ) hr.allRanks hx

end OrbitProof
