module

public import OrbitProof.RealPlanes.Descent
public import OrbitProof.Conjugation.Real
public import OrbitProof.Algebra.Composite

/-!
# Complexification of real specialization

The real and imaginary parts of coefficients in the perturbation field
belong to its real part. Extending the specialization componentwise thus
fixes the perturbation field.
-/

@[expose] public noncomputable section

namespace OrbitProof.RealDescent

open Filter

def complexSeq : SeqRing ℝ →+* SeqRing ℂ where
  toFun := Germ.map Complex.ofRealHom
  map_zero' := by
    change (↑(fun _ : ℕ => ((0 : ℝ) : ℂ)) : SeqRing ℂ) = _
    simp only [Complex.ofReal_zero]
    rfl
  map_one' := by
    change (↑(fun _ : ℕ => ((1 : ℝ) : ℂ)) : SeqRing ℂ) = _
    simp only [Complex.ofReal_one]
    rfl
  map_add' u v := by
    induction u, v using Germ.inductionOn₂ with
    | _ f g =>
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun n => Complex.ofReal_add (f n) (g n)
  map_mul' u v := by
    induction u, v using Germ.inductionOn₂ with
    | _ f g =>
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun n => Complex.ofReal_mul (f n) (g n)

def realLift (x : algebraicClosure orbitReal ℝ) : orbitClosure :=
  ⟨((x : ℝ) : ℂ), mem_algebraicClosure_iff.mpr
    (IsIntegral.map_of_comp_eq orbitRealIncl Complex.ofRealHom rfl
      (mem_algebraicClosure_iff.mp x.property).isIntegral).isAlgebraic⟩

variable {L : Subfield ℝ} (hL : orbitReal ≤ L)

def parts : IntermediateField orbitField ℂ where
  carrier := {z | z.re ∈ L ∧ z.im ∈ L}
  zero_mem' := ⟨L.zero_mem, L.zero_mem⟩
  one_mem' := ⟨L.one_mem, L.zero_mem⟩
  add_mem' h g := ⟨L.add_mem h.1 g.1, L.add_mem h.2 g.2⟩
  mul_mem' h g := ⟨by rw [Complex.mul_re]; exact L.sub_mem (L.mul_mem h.1 g.1) (L.mul_mem h.2 g.2),
    by rw [Complex.mul_im]; exact L.add_mem (L.mul_mem h.1 g.2) (L.mul_mem h.2 g.1)⟩
  algebraMap_mem' z := ⟨hL (re_mem_orbitReal z.property), hL (im_mem_orbitReal z.property)⟩
  inv_mem' z h := by
    have hn : Complex.normSq z ∈ L := L.add_mem (L.mul_mem h.1 h.1) (L.mul_mem h.2 h.2)
    exact ⟨by rw [Complex.inv_re]; exact L.div_mem h.1 hn,
      by rw [Complex.inv_im]; exact L.div_mem (L.neg_mem h.2) hn⟩

def realPart (z : parts hL) : L := ⟨(z : ℂ).re, z.property.1⟩
def imagPart (z : parts hL) : L := ⟨(z : ℂ).im, z.property.2⟩

def complexify (σ : L →+* SeqRing ℝ) : parts hL →+* SeqRing ℂ where
  toFun z := complexSeq (σ (realPart hL z)) + complexSeq (σ (imagPart hL z)) * constant ℂ Complex.I
  map_zero' := by
    rw [show realPart hL 0 = 0 from rfl, show imagPart hL 0 = 0 from rfl]
    simp
  map_one' := by
    rw [show realPart hL 1 = 1 from rfl, show imagPart hL 1 = 0 from rfl]
    simp
  map_add' z w := by
    rw [show realPart hL (z+w) = realPart hL z + realPart hL w from rfl,
      show imagPart hL (z+w) = imagPart hL z + imagPart hL w from rfl]
    simp only [map_add]
    ring
  map_mul' z w := by
    rw [show realPart hL (z*w) =
        realPart hL z * realPart hL w - imagPart hL z * imagPart hL w from
          Subtype.ext (Complex.mul_re (z : ℂ) w),
      show imagPart hL (z*w) =
        realPart hL z * imagPart hL w + imagPart hL z * realPart hL w from
          Subtype.ext (Complex.mul_im (z : ℂ) w)]
    have hi : constant ℂ Complex.I ^ 2 = -1 := by
      rw [sq, ← map_mul, Complex.I_mul_I, map_neg, map_one]
    simp only [map_add, map_sub, map_mul]
    linear_combination -complexSeq (σ (imagPart hL z)) * complexSeq (σ (imagPart hL w)) * hi

theorem complexify_fixes {σ : L →+* SeqRing ℝ}
    (hc : ∀ z : L, (z : ℝ) ∈ orbitReal → σ z = constant ℝ z) (z : orbitField) :
    complexify hL σ (algebraMap orbitField (parts hL) z) = constant ℂ (z : ℂ) := by
  let u := algebraMap orbitField (parts hL) z
  change complexSeq (σ (realPart hL u)) +
    complexSeq (σ (imagPart hL u)) * constant ℂ Complex.I = _
  rw [hc _ (re_mem_orbitReal z.property), hc _ (im_mem_orbitReal z.property)]
  exact congrArg (constant ℂ) (Complex.re_add_im (z : ℂ))

theorem complexify_real (σ : L →+* SeqRing ℝ) (x : L) :
    complexify hL σ ⟨((x : ℝ) : ℂ), x.property, L.zero_mem⟩ = complexSeq (σ x) := by
  change complexSeq (σ x) + complexSeq (σ 0) * constant ℂ Complex.I = _
  simp

end OrbitProof.RealDescent
