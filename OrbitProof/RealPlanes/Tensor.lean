module

public import OrbitProof.Algebra.Transfer

/-!
# Specializing a formal determinant to a commutative ring

The specialization target may have zero divisors. Injectivity is used only
to pull a vanishing determinant back to the smaller tensor product.
-/

public section

namespace OrbitProof.RealDescent

open Matrix
open scoped TensorProduct

variable {E A F B T P I D : Type} [Field E] [CommRing A] [CommRing F]
    [CommRing B] [CommRing T] [CommRing P]
    [Algebra E A] [Algebra E F] [Algebra E B]
    [Fintype I] [DecidableEq I] [Fintype D]

theorem tensor_specialize (U : Matrix I D F) (V : Matrix D I A)
    (i : A →ₐ[E] B) (hi : Function.Injective i) (φ : B ⊗[E] F →+* T)
    (hφ : Function.Injective φ) (u : F → T) (v : B → T)
    (hu : ∀ x, φ ((1 : B) ⊗ₜ[E] x) = u x) (hv : ∀ y, φ (y ⊗ₜ[E] (1 : F)) = v y)
    (r : F →+* P) (s : A →+* P)
    (hfix : ∀ z : E, s (algebraMap E A z) = r (algebraMap E F z))
    (he : (U.map u * (V.map i).map v).det = 0) :
    (U.map r * V.map s).det = 0 := by
  let j := Algebra.TensorProduct.map i (AlgHom.id E F)
  let α (x : F) := (1 : A) ⊗ₜ[E] x
  let β (y : A) := y ⊗ₜ[E] (1 : F)
  let f := φ.comp j.toRingHom
  have hf : Function.Injective f := hφ.comp (scalar_extend_left_injective i hi)
  have hz : (U.map α * V.map β).det = 0 := by
    apply hf
    rw [map_zero, map_product_det f U V α β u (v ∘ i)]
    · exact he
    · intro x
      simpa [f, j, α] using hu x
    · intro y
      exact hv (i y)
  let := (r.comp (algebraMap E F)).toAlgebra
  let s' : A →ₐ[E] P := { s with commutes' := hfix }
  let r' : F →ₐ[E] P := { r with commutes' := fun _ => rfl }
  let g := (Algebra.TensorProduct.productMap s' r').toRingHom
  rw [← map_product_det g U V α β r s, hz, map_zero]
  · intro x
    change g (α x) = r' x
    simp [g, α]
  · intro y
    change g (β y) = s' y
    simp [g, β]

end OrbitProof.RealDescent
