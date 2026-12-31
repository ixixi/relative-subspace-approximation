module

public import OrbitProof.RealPlanes.Closure
public import OrbitProof.RealPlanes.Complex
public import OrbitProof.RealPlanes.Matrix
public import OrbitProof.RealPlanes.Tensor

/-! # Equivalence of the real numerical and formal plane tests -/

public noncomputable section

namespace OrbitProof

open Filter Matrix RealDescent

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {Ω : IntermediateField k ℂ} {X : Matrix I J (composite Ω)}

local instance (priority := high) instFormalDescent (Ω : IntermediateField k ℂ) :
    Field (FormalField Ω) := FractionRing.field _

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 650000 in
theorem R0Real.fr (hΩ : Ω.LinearDisjoint orbitField) (hr : R0Real X) : FR hΩ X := by
  intro C hC he
  obtain ⟨L, σ, hL, hs, hσ, hc⟩ := finite_extension orbitReal
    (Set.finite_range (fun p : (J ⊕ I) × I => C p.1 p.2))
  let A := parts hL
  let t := complexify hL σ
  let v (j : J ⊕ I) (i : I) : L := ⟨C j i, hs ⟨(j, i), rfl⟩⟩
  let V : Matrix (J ⊕ I) I A :=
    Matrix.of fun j i => ⟨((C j i : ℝ) : ℂ), (v j i).property, L.zero_mem⟩
  obtain ⟨f, hf⟩ := exists_full_col_minor (Products.col_map Complex.ofRealHom hC)
  have hf' : (V.submatrix f id).det ≠ 0 := by
    intro h
    have hz := congrArg A.val.toRingHom h
    rw [RingHom.map_det, map_zero] at hz
    exact hf hz
  let U := (errorMatrix X).map (composite Ω).val
  have hz : (U.map (constant ℂ) * V.map t).det = 0 :=
    tensor_specialize (errorMatrix X) V A.val Subtype.val_injective
      (sharpTensor hΩ) (sharpTensor_injective hΩ) (sharp hΩ) (rightScalar Ω)
      (fun _ => rfl) (sharpTensor_left hΩ) ((constant ℂ).comp (composite Ω).val.toRingHom)
      t (complexify_fixes hL hc) he
  choose a ha _ using fun j i => hσ (v j i)
  let B (n : ℕ) : Matrix (J ⊕ I) I orbitClosure := Matrix.of fun j i => realLift (a j i n)
  let Z := fun n => (B n).map orbitClosure.val
  have hZ : ∀ j i, (↑(fun n => Z n j i) : SeqRing ℂ) = t (V j i) := by
    intro j i
    exact (congrArg complexSeq (ha j i)).trans (complexify_real hL σ (v j i)).symm
  obtain ⟨n, hn, hn'⟩ := ((eventually_minor V t Z hZ hf').and
    (eventually_product V t Z hZ U hz)).exists
  refine hr (B n) (fun _ _ => Complex.ofReal_im _) (indep_of_minor (f := f) ?_) hn'
  intro h
  have h' := congrArg orbitClosure.val.toRingHom h
  rw [RingHom.map_det, map_zero] at h'
  exact hn h'

theorem realTests_iff (hΩ : Ω.LinearDisjoint orbitField) :
    FR hΩ X ↔ R0Real X := ⟨FR.r0Real, R0Real.fr hΩ⟩

theorem R0Real.parameters (hΩ : ST Ω) (hr : R0Real X) (hx : ∀ i j, (X i j : ℂ).im = 0) :
    ParameterBound (composite Ω).val.toRingHom X :=
  (hr.fr (separation hΩ)).parameters hΩ hx

theorem R0Real.shift (hΩ : ST Ω) (hr : R0Real X) (hx : ∀ i j, (X i j : ℂ).im = 0) :
    ShiftBound (composite Ω).val.toRingHom X :=
  OrbitProof.shift (hr.parameters hΩ hx)

theorem R0Real.nearestShift (hΩ : ST Ω) (hr : R0Real X) (hx : ∀ i j, (X i j : ℂ).im = 0) :
    NearestShiftBound (composite Ω).val.toRingHom X :=
  OrbitProof.nearestShift (hr.shift hΩ hx)

end OrbitProof
