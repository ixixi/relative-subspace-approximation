module

public import OrbitProof.Conjugation.Orbit

/-! The real part of the perturbation field and its canonical inclusion. -/

@[expose] public noncomputable section

namespace OrbitProof

/-- The real elements of the perturbation field, as a subfield of the reals. -/
abbrev orbitReal : Subfield ℝ := orbitField.toSubfield.comap Complex.ofRealHom

theorem mem_orbitReal {x : ℝ} : x ∈ orbitReal ↔ (x : ℂ) ∈ orbitField := Iff.rfl

def orbitRealIncl : orbitReal →+* orbitField :=
  (Complex.ofRealHom.comp orbitReal.subtype).codRestrict orbitField (fun x => x.property)

theorem orbitRealIncl_apply (x : orbitReal) :
    (orbitRealIncl x : ℂ) = (x.val : ℂ) := rfl

theorem I_mem_orbitField : Complex.I ∈ orbitField := by
  apply IsOrbit.algebraic
  apply mem_algebraicClosure_iff'.mpr
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [Complex.I_sq]
  exact isIntegral_one.neg

theorem re_mem_orbitReal {z : ℂ} (h : z ∈ orbitField) : z.re ∈ orbitReal := by
  rw [mem_orbitReal, Complex.re_eq_add_conj]
  exact orbitField.div_mem (orbitField.add_mem h (conj_mem_orbitField h))
    (by simp)

theorem im_mem_orbitReal {z : ℂ} (h : z ∈ orbitField) : z.im ∈ orbitReal := by
  rw [mem_orbitReal, Complex.im_eq_sub_conj]
  exact orbitField.div_mem (orbitField.sub_mem h (conj_mem_orbitField h))
    (orbitField.mul_mem (by simp) I_mem_orbitField)

end OrbitProof
