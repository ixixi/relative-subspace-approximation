module

public import OrbitProof.Pivot.DetPolynomial

/-!
# The obstruction to taking a numerical limit first

Two distinct tensors can have the same numerical value. The projection in
the proof is linear over the algebraic numbers, not over the complex numbers.
-/

@[expose] public section

open TensorProduct

namespace OrbitProof

private theorem applySub {R : Type} [CommRing R] (f : R →+* ℂ) (a b : R) :
    f (a - b) = f a - f b := map_sub f a b

theorem tensorValue_kernel {Ω : IntermediateField k ℂ} {ω : Ω} (hω : (ω : ℂ) ∉ k) :
    ω ⊗ₜ[k] (1 : ℂ) - (1 : Ω) ⊗ₜ[k] (ω : ℂ) ≠ 0 ∧
      tensorValue Ω (ω ⊗ₜ[k] (1 : ℂ) - (1 : Ω) ⊗ₜ[k] (ω : ℂ)) = 0 := by
  constructor
  · let S := Submodule.span k ({1} : Set ℂ)
    have hn : (ω : ℂ) ∉ S := by
      intro h
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
      apply hω
      rw [← ha, Algebra.smul_def, mul_one]
      exact a.property
    obtain ⟨f, hf, hS⟩ := Submodule.exists_le_ker_of_notMem hn
    have hf₁ : f 1 = 0 := hS (Submodule.subset_span (Set.mem_singleton _))
    intro h
    have he := congrArg (fun z => TensorProduct.rid k Ω (f.lTensor Ω z)) (sub_eq_zero.mp h)
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hf₁, map_zero, zero_mul,
      Algebra.smul_def, mul_one] at he
    exact hf ((algebraMap k Ω).injective (he.symm.trans (map_zero _).symm))
  · rw [applySub, tensorValue_tmul, tensorValue_tmul]
    simp

end OrbitProof
