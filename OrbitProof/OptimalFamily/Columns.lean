module

public import OrbitProof.RealPlanes.Formal

/-! Both square tests persist when denominator columns are omitted or
reindexed. Extend the corresponding rows of a test matrix by zero. -/

public noncomputable section

namespace OrbitProof

open Matrix

variable {I J D K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [Fintype D]
    [Field K] [Field L]

theorem test_columns (X : Matrix I J K) (ρ : L →+* K)
    (h : ∀ C : Matrix J I L, LinearIndependent L C.col → (X * C.map ρ).det ≠ 0)
    (e : D → J) (he : Function.Injective e)
    (C : Matrix D I L) (hC : LinearIndependent L C.col) :
    (X.submatrix id e * C.map ρ).det ≠ 0 := by
  let B : Matrix J I L := Matrix.of (Function.extend e C (0 : Matrix J I L))
  have hv (d : D) : B (e d) = C d := he.extend_apply C (0 : Matrix J I L) d
  have hz (j : J) (hj : j ∉ Set.range e) : B j = 0 :=
    Function.extend_apply' C (0 : Matrix J I L) j hj
  have hb : LinearIndependent L B.col := by
    let p : (J → L) →ₗ[L] D → L :=
      { toFun := fun x => x ∘ e
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    apply LinearIndependent.of_comp p
    have hc : p ∘ B.col = C.col := by
      funext i d
      exact congrFun (hv d) i
    rwa [hc]
  have hm : X.submatrix id e * C.map ρ = X * B.map ρ := by
    ext i j
    rw [mul_apply, mul_apply]
    refine Fintype.sum_of_injective e he _ _ ?_ ?_
    · intro a ha
      simp [hz a ha]
    · intro a
      simp [hv a]
  rw [hm]
  exact h B hb

variable {Ω : IntermediateField k ℂ} {X : Matrix I J (composite Ω)}

omit [Fintype J] [Fintype D] [Fintype I] [Field K] in
theorem errorMatrix_columns (X : Matrix I J (composite Ω)) (e : D → J)
    (f : composite Ω → K) :
    (errorMatrix (X.submatrix id e)).map f =
      ((errorMatrix X).map f).submatrix id (Sum.map e id) := by
  ext i (d | j) <;> rfl

theorem R0.columns (hx : R0 X) (e : D → J) (he : Function.Injective e) :
    R0 (X.submatrix id e) := by
  intro C hC
  rw [errorMatrix_columns]
  exact test_columns _ orbitClosure.val.toRingHom hx _
    (Sum.map_injective.mpr ⟨he, Function.injective_id⟩) C hC

local instance (priority := high) instColumnField (Ω : IntermediateField k ℂ) :
    Field (FormalField Ω) := FractionRing.field _

theorem FR.columns {hΩ : Ω.LinearDisjoint orbitField} (hx : FR hΩ X)
    (e : D → J) (he : Function.Injective e) : FR hΩ (X.submatrix id e) := by
  intro C hC
  rw [errorMatrix_columns]
  exact test_columns _ (Products.onReal (rightScalar Ω)) hx _
    (Sum.map_injective.mpr ⟨he, Function.injective_id⟩) C hC

end OrbitProof
