module

public import OrbitProof.Algebra.Sharp

/-! Powers of the parameter remain independent over the right complex scalars. -/

@[expose] public noncomputable section

namespace OrbitProof.RealExample

open scoped TensorProduct
open Polynomial

theorem powers_iff {K A : Type} [Field K] [CommRing A] [Algebra K A] (x : A) :
    Transcendental K x ↔ LinearIndependent K (fun n : ℕ => x ^ n) := by
  let f := (aeval x : Polynomial K →ₐ[K] A).toLinearMap
  have he : f ∘ basisMonomials K = (fun n : ℕ => x ^ n) := by
    funext n
    simp [f, monomial_one_right_eq_X_pow]
  rw [transcendental_iff_injective, ← he]
  constructor
  · intro h
    exact (basisMonomials K).linearIndependent.map' f (LinearMap.ker_eq_bot.mpr h)
  · exact LinearMap.injective_of_linearIndependent (basisMonomials K).span_eq

/-- A tensor embedding preserves transcendence over the other factor. -/
theorem tensor_transcendental {K A B T : Type} [Field K] [Field A] [Field B] [Field T]
    [Algebra K A] [Algebra K B] (ρ : A →+* T) (χ : B →+* T) (g : A ⊗[K] B →+* T)
    (hg : Function.Injective g)
    (hl : ∀ a : A, g (a ⊗ₜ[K] (1 : B)) = ρ a)
    (hr : ∀ b : B, g ((1 : A) ⊗ₜ[K] b) = χ b)
    {x : B} (hx : Transcendental K x) :
    letI := ρ.toAlgebra
    Transcendental A (χ x) := by
  let := ρ.toAlgebra
  have hp := Module.Flat.linearIndependent_one_tmul (S := A) ((powers_iff x).mp hx)
  let f : (A ⊗[K] B) →ₐ[A] T := { g with commutes' := hl }
  have hf : Function.Injective f.toLinearMap := hg
  have hpow : f.toLinearMap ∘ (fun n : ℕ => (1 : A) ⊗ₜ[K] (x ^ n)) =
      (fun n : ℕ => χ x ^ n) := by
    funext n
    change g ((1 : A) ⊗ₜ[K] (x ^ n)) = _
    rw [hr, map_pow]
  apply (powers_iff _).mpr
  rw [← hpow]
  exact hp.map' _ (LinearMap.ker_eq_bot.mpr hf)

variable {Ω : IntermediateField k ℂ}

local instance (priority := high) instFormal (Ω : IntermediateField k ℂ) : Field (FormalField Ω) :=
  FractionRing.field _

/-- The right copy of the complex field is the coefficient field here. -/
theorem sharp_transcendental (h : Ω.LinearDisjoint orbitField)
    {x : composite Ω} (hx : (x : ℂ) ∉ orbitField) :
    letI := (rightScalar Ω).toAlgebra
    Transcendental ℂ (sharp h x) := by
  have ht : Transcendental orbitField x := by
    intro ha
    exact (composite_transcendental h x.property hx).of_tower_top orbitField
      (ha.algHom (composite Ω).val)
  exact tensor_transcendental (rightScalar Ω) (sharp h) (sharpTensor h)
    (sharpTensor_injective h) (sharpTensor_left h) (fun _ => rfl) ht

end OrbitProof.RealExample
