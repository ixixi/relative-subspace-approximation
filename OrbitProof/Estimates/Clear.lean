module

public import OrbitProof.Algebra.Composite

/-! # One denominator and one perturbation tuple for all entries -/

@[expose] public noncomputable section
namespace OrbitProof

open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin Classical

variable {Ω : IntermediateField k ℂ}

/-- The left factor in the compositum. -/
def coeLeft (w : Ω) : composite Ω := ⟨w, IntermediateField.subset_adjoin _ _ w.property⟩

set_option synthInstance.maxHeartbeats 120000 in
/-- Clear a single denominator for an entire finite family, including all
coordinate rows that may later be used. -/
theorem clearCoefficients {I : Type} [Fintype I] (h : Ω.LinearDisjoint orbitField)
    (L : I → composite Ω) :
    ∃ (d : composite Ω), d ≠ 0 ∧
      ∃ (A : Type) (_ : Fintype A) (c : I → A → Ω) (u : A → orbitField),
        ∀ i, ∑ a, coeLeft (c i a) * algebraMap orbitField (composite Ω) (u a) = d * L i := by
  let R := Algebra.adjoin orbitField (Ω : Set ℂ)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) L
  choose f hf using hd
  let D := algebraMap R (composite Ω) (d : R)
  have hD : D ≠ 0 := (IsLocalization.map_units (composite Ω) d).ne_zero
  have hrep (i : I) : algebraMap R (composite Ω) (f i) = D * L i := by
    rw [← Algebra.smul_def]
    exact hf i
  let E := Composite.mulEquiv h
  choose n u c he using fun i => TensorProduct.exists_sum_tmul_eq (E.symm (f i))
  let A := Σ i, Fin (n i)
  let U (a : A) := u a.1 a.2
  let C (i : I) (a : A) := if a.1 = i then c a.1 a.2 else 0
  refine ⟨D, hD, A, inferInstance, C, U, fun i => ?_⟩
  have hentry (v : orbitField) (w : Ω) :
      coeLeft w * algebraMap orbitField (composite Ω) v =
      algebraMap R (composite Ω) (E (v ⊗ₜ[k] w)) := by
    apply Subtype.ext
    change (w : ℂ) * (v : ℂ) = (Composite.mulEquiv h (v ⊗ₜ[k] w) : ℂ)
    rw [Composite.mulEquiv_apply, mul_comm]
  have hr : ∑ a : A, U a ⊗ₜ[k] C i a = E.symm (f i) := by
    rw [he, Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · simp only [U, C, ite_eq_left rfl]
    · intro j _ hj
      simp [C, hj]
    · simp
  simp_rw [hentry]
  rw [← hrep, ← E.apply_symm_apply (f i), ← hr, map_sum E, map_sum (algebraMap R (composite Ω))]

end OrbitProof
