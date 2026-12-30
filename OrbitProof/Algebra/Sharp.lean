module

public import OrbitProof.Algebra.Composite
public import OrbitProof.Algebra.Localize

/-! # Separation after algebraic extension and the formal embedding

Specializing the right field to the algebraic closure proves linear
disjointness over E. Taking the full complex field gives a simultaneous
formal embedding of the compositum and the right complex coordinates.
-/

@[expose] public noncomputable section

namespace OrbitProof

open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin

namespace Composite

variable {B U : Type} [Field B] [Field U] [Algebra B U] {Ω E : IntermediateField B U}
  (L : Type) [Field L] [Algebra E L] [Algebra B L] [IsScalarTower B E L]

abbrev intoFrac (A : Type) [CommRing A] : A →+* FractionRing A := algebraMap A (FractionRing A)

theorem fractionEmbedding [IsDomain (Ω ⊗[B] L)] (h : Ω.LinearDisjoint E) :
    ∃ f : L ⊗[E] IntermediateField.adjoin E (Ω : Set U) →+* FractionRing (Ω ⊗[B] L),
      Function.Injective f ∧ ∀ (l : L) (e : E) (w : Ω),
        f (l ⊗ₜ[E] algebraMap (Algebra.adjoin E (Ω : Set U))
          (IntermediateField.adjoin E (Ω : Set U)) (mulEquiv h (e ⊗ₜ[B] w))) =
        intoFrac (Ω ⊗[B] L) (w ⊗ₜ[B] (e • l)) := by
  let c := (Algebra.TensorProduct.comm B L Ω).toRingEquiv
  let g := (intoFrac (Ω ⊗[B] L)).comp
    (c.toRingHom.comp (baseEquiv L h).toAlgHom.toRingHom)
  have hg : Function.Injective g := (IsFractionRing.injective (Ω ⊗[B] L) (FractionRing (Ω ⊗[B] L))).comp
    (c.injective.comp (baseEquiv L h).injective)
  obtain ⟨f, hf, he⟩ := extend_fraction_tensor (IntermediateField.adjoin E (Ω : Set U)) g hg
  refine ⟨f, hf, fun l e w => ?_⟩
  rw [he]
  simp [g, c, baseEquiv_apply]

theorem compositeDomain [IsAlgClosed B] (h : Ω.LinearDisjoint E) :
    IsDomain (L ⊗[E] IntermediateField.adjoin E (Ω : Set U)) := by
  have := tensorDomain B Ω L
  obtain ⟨f, hf, _⟩ := fractionEmbedding L h
  exact hf.isDomain f

theorem disjoint_closure [IsAlgClosed B] (h : Ω.LinearDisjoint E) :
    (IntermediateField.adjoin E (Ω : Set U)).LinearDisjoint (algebraicClosure E U) := by
  let F := IntermediateField.adjoin E (Ω : Set U)
  let L := algebraicClosure E U
  have := compositeDomain L h
  have : IsDomain (F ⊗[E] L) := (Algebra.TensorProduct.comm E F L).toMulEquiv.isDomain
  exact IntermediateField.LinearDisjoint.of_isField
    (Algebra.TensorProduct.isField_of_isAlgebraic E F L (.inr inferInstance))

end Composite

variable {Ω : IntermediateField k ℂ}

scoped instance algebraicsClosed : IsAlgClosed k := IsAlgClosure.isAlgClosed ℚ
scoped instance orbitClosureClosed : IsAlgClosed orbitClosure := IsAlgClosure.isAlgClosed orbitField

theorem composite_disjoint (h : Ω.LinearDisjoint orbitField) :
    (composite Ω).LinearDisjoint orbitClosure :=
  Composite.disjoint_closure h

theorem composite_transcendental (h : Ω.LinearDisjoint orbitField) {x : ℂ}
    (hx : x ∈ composite Ω) (hx' : x ∉ orbitField) : Transcendental orbitClosure x := by
  intro halg
  have hc : x ∈ orbitClosure :=
    mem_algebraicClosure_iff.mpr (isIntegral_trans (R := orbitField) x halg.isIntegral).isAlgebraic
  have hi : x ∈ composite Ω ⊓ orbitClosure := ⟨hx, hc⟩
  rw [(composite_disjoint h).inf_eq_bot, IntermediateField.mem_bot] at hi
  obtain ⟨y, rfl⟩ := hi
  exact hx' y.property

scoped instance formalDomain (Ω : IntermediateField k ℂ) : IsDomain (Ω ⊗[k] ℂ) :=
  tensorDomain k Ω ℂ

abbrev FormalField (Ω : IntermediateField k ℂ) := FractionRing (Ω ⊗[k] ℂ)

/-- The right coordinates always live in the right tensor factor. -/
def rightScalar (Ω : IntermediateField k ℂ) : ℂ →+* FormalField Ω :=
  (algebraMap (Ω ⊗[k] ℂ) (FormalField Ω)).comp
    (Algebra.TensorProduct.includeRight (R := k) (A := Ω)).toRingHom

def sharpTensor (h : Ω.LinearDisjoint orbitField) :
    ℂ ⊗[orbitField] composite Ω →+* FormalField Ω :=
  (Composite.fractionEmbedding ℂ h).choose

theorem sharpTensor_injective (h : Ω.LinearDisjoint orbitField) :
    Function.Injective (sharpTensor h) :=
  (Composite.fractionEmbedding ℂ h).choose_spec.1

/-- SHARP. The map from the compositum exists after separation. -/
def sharp (h : Ω.LinearDisjoint orbitField) : composite Ω →+* FormalField Ω :=
  (sharpTensor h).comp Algebra.TensorProduct.includeRight.toRingHom

theorem sharp_left (h : Ω.LinearDisjoint orbitField) (w : Ω) :
    sharp h (⟨w, IntermediateField.subset_adjoin _ _ w.property⟩ : composite Ω) =
      algebraMap (Ω ⊗[k] ℂ) (FormalField Ω) (w ⊗ₜ[k] (1 : ℂ)) := by
  have e := (Composite.fractionEmbedding ℂ h).choose_spec.2 1 1 w
  have hw : algebraMap (Algebra.adjoin orbitField (Ω : Set ℂ)) (composite Ω)
      (Composite.mulEquiv h ((1 : orbitField) ⊗ₜ[k] w)) =
        (⟨w, IntermediateField.subset_adjoin _ _ w.property⟩ : composite Ω) := by
    apply Subtype.ext
    simp [Composite.mulEquiv_apply]
  rw [hw, one_smul] at e
  exact e

theorem sharpTensor_left (h : Ω.LinearDisjoint orbitField) (z : ℂ) :
    sharpTensor h (z ⊗ₜ[orbitField] (1 : composite Ω)) = rightScalar Ω z := by
  have e := (Composite.fractionEmbedding ℂ h).choose_spec.2 z 1 1
  rw [one_smul, ← Algebra.TensorProduct.one_def, map_one, map_one] at e
  exact e

theorem sharp_right (h : Ω.LinearDisjoint orbitField) (u : orbitField) :
    sharp h (algebraMap orbitField (composite Ω) u) = rightScalar Ω u := by
  change sharpTensor h ((1 : ℂ) ⊗ₜ[orbitField] algebraMap orbitField (composite Ω) u) = _
  rw [← Algebra.TensorProduct.tmul_one_eq_one_tmul, sharpTensor_left]
  rfl

end OrbitProof
