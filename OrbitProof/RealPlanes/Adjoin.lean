module

public import OrbitProof.RealPlanes.Germ
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # Extending the specialization to one field generator -/

public noncomputable section

namespace OrbitProof.RealDescent

open Filter Topology Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin nonZeroDivisors

variable {K L : Subfield ℝ} {σ : L →+* SeqRing ℝ}

private theorem lift_generator (x : ℝ) (u : SeqRing ℝ)
    (h : eval₂ σ u (minpoly L x) = 0) :
    ∃ ρ : Algebra.adjoin L {x} →+* SeqRing ℝ,
      ρ ⟨x, Algebra.self_mem_adjoin_singleton L x⟩ = u ∧
      ∀ z : L, ρ (algebraMap L (Algebra.adjoin L {x}) z) = σ z := by
  let := σ.toAlgebra
  let g := Algebra.adjoin.liftSingleton L x u (show aeval u (minpoly L x) = 0 from h)
  refine ⟨g.toRingHom, ?_, fun z => g.commutes z⟩
  let e := AlgEquiv.adjoinSingletonEquivAdjoinRootMinpoly L x
  have he : e.symm (AdjoinRoot.root (minpoly L x)) =
      ⟨x, Algebra.self_mem_adjoin_singleton L x⟩ := by
    change AdjoinRoot.Minpoly.toAdjoin L x (AdjoinRoot.root (minpoly L x)) = _
    unfold AdjoinRoot.Minpoly.toAdjoin
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  rw [← he]
  change AdjoinRoot.liftAlgHom (minpoly L x) (Algebra.ofId L (SeqRing ℝ)) u h
    (e (e.symm _)) = _
  rw [AlgEquiv.apply_symm_apply]
  exact AdjoinRoot.liftAlgHom_root (minpoly L x) (Algebra.ofId L (SeqRing ℝ)) u h

theorem extend (hσ : ∀ z : L, Tracks K z (σ z))
    (x : ℝ) (u : SeqRing ℝ) (hu : Tracks K x u)
    (h : eval₂ σ u (minpoly L x) = 0) :
    ∃ τ : IntermediateField.adjoin L {x} →+* SeqRing ℝ,
      (∀ z : IntermediateField.adjoin L {x}, Tracks K z (τ z)) ∧
      ∀ z : L, τ (algebraMap L (IntermediateField.adjoin L {x}) z) = σ z := by
  let A := Algebra.adjoin L {x}
  let F := IntermediateField.adjoin L {x}
  obtain ⟨ρ, hx, hρ⟩ := lift_generator x u h
  have hall : ∀ z : A, Tracks K z (ρ z) := by
    rintro ⟨z, hz⟩
    refine Algebra.adjoin_induction (p := fun z hz => Tracks K z (ρ ⟨z, hz⟩))
      ?_ ?_ ?_ ?_ hz
    · rintro _ (rfl : _ = x)
      rw [hx]
      exact hu
    · intro z
      change Tracks K (z : ℝ) (ρ (algebraMap L A z))
      rw [hρ]
      exact hσ z
    · intro z w hz hw h₁ h₂
      change Tracks K (z + w) (ρ (⟨z, hz⟩ + ⟨w, hw⟩))
      rw [map_add]
      exact h₁.add h₂
    · intro z w hz hw h₁ h₂
      change Tracks K (z * w) (ρ (⟨z, hz⟩ * ⟨w, hw⟩))
      rw [map_mul]
      exact h₁.mul h₂
  have hn : ∀ b : A⁰, ((b.val : A) : ℝ) ≠ 0 := fun b e =>
    nonZeroDivisors.ne_zero b.property (Subtype.ext e)
  have hunit : ∀ b : A⁰, IsUnit (ρ b.val) := fun b => (hall _).unit (hn b)
  let τ : F →+* SeqRing ℝ := IsLocalization.lift hunit
  have ht : ∀ a : A, τ (algebraMap A F a) = ρ a := IsLocalization.lift_eq hunit
  refine ⟨τ, fun z => ?_, fun z => (ht (algebraMap L A z)).trans (hρ z)⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj A⁰ z
  have hz : (z : ℝ) = (a : ℝ) / b.val :=
    (eq_div_iff (hn b)).mpr (congrArg Subtype.val hab)
  have hw : τ z * ρ b.val = ρ a := by
    rw [← ht, ← ht, ← map_mul, hab]
  exact hz.symm ▸ (hall a).div (hall b.val) (hn b) hw

end OrbitProof.RealDescent
