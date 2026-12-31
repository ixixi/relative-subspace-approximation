module

public import OrbitProof.RealPlanes.Formal

/-! # Numerical tests over the real part of the algebraic closure -/

public noncomputable section

namespace OrbitProof

open Matrix
open scoped TensorProduct

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {Ω : IntermediateField k ℂ} {X : Matrix I J (composite Ω)}

local instance (priority := high) instFormalClosure (Ω : IntermediateField k ℂ) :
    Field (FormalField Ω) := FractionRing.field _

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 650000 in
private theorem zero_to_formal (hΩ : Ω.LinearDisjoint orbitField)
    (U : Matrix I J (composite Ω)) (C : Matrix J I orbitClosure)
    (h : (U.map (fun x => (x : ℂ)) * C.map (fun x => (x : ℂ))).det = 0) :
    (U.map (sharp hΩ) * C.map (fun x => rightScalar Ω (x : ℂ))).det = 0 := by
  let u (x : composite Ω) := (1 : orbitClosure) ⊗ₜ[orbitField] x
  let v (y : orbitClosure) := y ⊗ₜ[orbitField] (1 : composite Ω)
  let m := Composite.mulMap (composite Ω) orbitClosure
  have ht : (U.map u * C.map v).det = 0 := by
    apply Composite.mulMap_injective (composite_disjoint hΩ)
    change m.toRingHom _ = m.toRingHom 0
    rw [map_zero, map_product_det m.toRingHom U C u v (fun x => (x : ℂ)) (fun x => (x : ℂ))]
    · exact h
    · intro x
      change (1 : ℂ) * x = _
      exact one_mul _
    · intro y
      change (y : ℂ) * 1 = _
      exact mul_one _
  let i := Algebra.TensorProduct.map orbitClosure.val (AlgHom.id orbitField (composite Ω))
  let f := (sharpTensor hΩ).comp i.toRingHom
  rw [← map_product_det f U C u v (sharp hΩ) (fun x => rightScalar Ω (x : ℂ)), ht, map_zero]
  · intro x
    rfl
  · intro x
    exact sharpTensor_left hΩ x

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 650000 in
theorem FR.r0Real {hΩ : Ω.LinearDisjoint orbitField} (hr : FR hΩ X) : R0Real X := by
  intro C hc hi h
  let B := C.map (fun y => (y : ℂ).re)
  have he : B.map Complex.ofRealHom = C.map orbitClosure.val := by
    ext i j
    exact Complex.ext rfl (hc i j).symm
  have hb : LinearIndependent ℝ B.col := by
    obtain ⟨f, hf⟩ := exists_full_col_minor (Products.col_map orbitClosure.val.toRingHom hi)
    apply indep_of_minor (f := f)
    intro hzero
    apply hf
    change ((C.map orbitClosure.val).submatrix f id).det = 0
    rw [← he]
    have e := congrArg Complex.ofRealHom hzero
    rw [RingHom.map_det, map_zero] at e
    exact e
  have hz := zero_to_formal hΩ (errorMatrix X) C h
  apply hr B hb
  change (_ * (B.map Complex.ofRealHom).map (rightScalar Ω)).det = 0
  rw [he]
  exact hz

end OrbitProof
