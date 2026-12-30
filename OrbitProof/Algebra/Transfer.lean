module

public import OrbitProof.Algebra.MatrixSpec
public import OrbitProof.Algebra.Sharp
public import OrbitProof.Algebra.Specialize
public import OrbitProof.Algebra.PlaneRank

/-! A nonzero determinant persists on every complex plane on the right. -/

public noncomputable section

namespace OrbitProof

open Matrix
open scoped TensorProduct

variable {D I A F B T : Type} [Fintype I] [DecidableEq I] [Fintype D]
    [CommRing A] [CommRing F] [CommRing B] [CommRing T]

omit [CommRing A] [CommRing F] in
theorem map_product_det (f : B →+* T) (U : Matrix I D F) (V : Matrix D I A)
    (u : F → B) (v : A → B) (u' : F → T) (v' : A → T)
    (hu : ∀ x, f (u x) = u' x) (hv : ∀ y, f (v y) = v' y) :
    f (U.map u * V.map v).det = (U.map u' * V.map v').det := by
  rw [RingHom.map_det]
  change ((U.map u * V.map v).map f).det = _
  rw [Matrix.map_mul]
  have h₁ : (U.map u).map f = U.map u' := by ext; exact hu _
  have h₂ : (V.map v).map f = V.map v' := by ext; exact hv _
  rw [h₁, h₂]

section

variable {E : Type} [Field E] [Algebra E A] [Algebra E F] [Algebra E B]

theorem scalar_extend_left_injective
    (i : A →ₐ[E] B) (hi : Function.Injective i) :
    Function.Injective (Algebra.TensorProduct.map i (AlgHom.id E F)) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := F) i.toLinearMap hi

/-- Test formal vanishing in the smaller tensor ring, then specialize
the entries of the moving plane. -/
theorem specialize_product_det (U : Matrix I D F) (V : Matrix D I A)
    (i : A →ₐ[E] B) (hi : Function.Injective i) (φ : B ⊗[E] F →+* T)
    (hφ : Function.Injective φ) (u : F → T) (v : B → T)
    (hu : ∀ x, φ ((1 : B) ⊗ₜ[E] x) = u x) (hv : ∀ y, φ (y ⊗ₜ[E] (1 : F)) = v y)
    (r : F →ₐ[E] B) (s : A →ₐ[E] B)
    (he : (U.map u * (V.map i).map v).det = 0) :
    (U.map r * V.map s).det = 0 := by
  let j := Algebra.TensorProduct.map i (AlgHom.id E F)
  let α (x : F) := (1 : A) ⊗ₜ[E] x
  let β (y : A) := y ⊗ₜ[E] (1 : F)
  let f := φ.comp j.toRingHom
  have hf : Function.Injective f := hφ.comp (scalar_extend_left_injective i hi)
  have hzero : (U.map α * V.map β).det = 0 := by
    apply hf
    rw [map_zero, map_product_det f U V α β u (v ∘ i)]
    · exact he
    · intro x
      simpa [f, j, α] using hu x
    · intro y
      exact hv (i y)
  let g := (Algebra.TensorProduct.productMap s r).toRingHom
  rw [← map_product_det g U V α β r s, hzero, map_zero]
  · intro x
    simp [g, α]
  · intro y
    simp [g, β]

end

variable {Ω : IntermediateField k ℂ} {J : Type} [Fintype J]
    {X : Matrix I J (composite Ω)}

local instance (priority := high) instFormal (Ω : IntermediateField k ℂ) : Field (FormalField Ω) :=
  FractionRing.field _

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 650000 in
theorem R0.formal (hΩ : Ω.LinearDisjoint orbitField) (hx : R0 X)
    (C : Matrix (J ⊕ I) I ℂ) (hC : LinearIndependent ℂ C.col) :
    ((errorMatrix X).map (sharp hΩ) * C.map (rightScalar Ω)).det ≠ 0 := by
  obtain ⟨A, V, σ, rfl, hi⟩ := specialize_matrix orbitClosure C hC
  intro he
  exact hx _ hi (specialize_product_det (errorMatrix X) V
    (A.val.restrictScalars orbitField) Subtype.val_injective (sharpTensor hΩ)
    (sharpTensor_injective hΩ) (sharp hΩ) (rightScalar Ω) (fun _ => rfl)
    (sharpTensor_left hΩ) (composite Ω).val (orbitClosure.val.comp (σ.restrictScalars orbitField))
    he)

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 650000 in
theorem R0.transfer (hΩ : Ω.LinearDisjoint orbitField) (hx : R0 X)
    {R : Type} [Fintype R] (C : Matrix (J ⊕ I) R ℂ) (hC : LinearIndependent ℂ C.col) :
    ((errorMatrix X).map (sharp hΩ) * C.map (rightScalar Ω)).rank =
      min (Fintype.card R) (Fintype.card I) :=
  rank_on_planes _ (rightScalar Ω) (by rw [Fintype.card_sum]; exact Nat.le_add_left _ _)
    (R0.formal hΩ hx) C hC

end OrbitProof
