module

public import Mathlib

/-! Scalar extension commutes with passage to a field of fractions. -/

public section

namespace OrbitProof

open scoped TensorProduct nonZeroDivisors

variable {E A L T : Type*} [Field E] [CommRing A] [Field L]
    [Field T] [Algebra E A] [Algebra E L]

/-- An embedding of the extended coefficient ring extends to the localization. -/
theorem extend_fraction_tensor (F : Type*) [Field F] [Algebra E F] [Algebra A F]
    [IsScalarTower E A F] [IsFractionRing A F]
    (g : L ⊗[E] A →+* T) (hg : Function.Injective g) :
    ∃ f : L ⊗[E] F →+* T, Function.Injective f ∧
      ∀ l : L, ∀ a : A, f (l ⊗ₜ[E] algebraMap A F a) = g (l ⊗ₜ[E] a) := by
  let j : L ⊗[E] A →ₐ[L] L ⊗[E] F :=
    Algebra.TensorProduct.map (AlgHom.id L L) (IsScalarTower.toAlgHom E A F)
  let := j.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom j
  let M := (nonZeroDivisors A).map
    (Algebra.TensorProduct.includeRight (R := E) (A := L))
  have hl : IsLocalization M (L ⊗[E] F) :=
    IsLocalization.tensorProduct_tensorProduct_right E L (nonZeroDivisors A) F rfl
  have hu (s : M) : IsUnit (g s) := by
    apply isUnit_iff_ne_zero.mpr
    intro he
    have h0 := hg (he.trans (map_zero g).symm)
    exact (IsLocalization.map_units (L ⊗[E] F) s).ne_zero (by rw [h0, map_zero])
  refine ⟨IsLocalization.lift hu, (IsLocalization.lift_injective_iff hu).mpr ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      exact (IsLocalization.lift_eq hu x).symm.trans
        ((congrArg (IsLocalization.lift hu : L ⊗[E] F →+* T) h).trans
          (IsLocalization.lift_eq hu y))
    · exact fun h => congrArg _ (hg h)
  · exact fun l a => IsLocalization.lift_eq hu (l ⊗ₜ[E] a)

end OrbitProof
