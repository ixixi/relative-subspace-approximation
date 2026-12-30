module

public import OrbitProof.Pivot.Pivot
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# The signed complementary minor identity

The equivalence e gives the original order of the columns. The permutation
σ puts the chart rows first. The complementary set can be empty.
-/

@[expose] public section

open Matrix TensorProduct Filter Topology

namespace OrbitProof

variable {I J D R : Type*} [CommRing R]

/-- Stack the row systems, preserving the given order of the columns. -/
def blockStack (e : I ⊕ J ≃ D) (P : Matrix I D R) (W : Matrix J D R) :
    Matrix (I ⊕ J) (I ⊕ J) R := Matrix.of fun i j => Sum.elim P W i (e j)

variable [Fintype I] [Fintype J] [Fintype D] [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
private theorem splitChart {A : Type*} (P : Matrix A D R) (C : Matrix D I R)
    (f : I ⊕ J ≃ D) (hid : C.submatrix (f ∘ Sum.inl) id = 1) :
    P.submatrix id (f ∘ Sum.inl) + P.submatrix id (f ∘ Sum.inr) *
      C.submatrix (f ∘ Sum.inr) id = P * C := by
  calc
    _ = P.submatrix id (f ∘ Sum.inl) * C.submatrix (f ∘ Sum.inl) id +
        P.submatrix id (f ∘ Sum.inr) * C.submatrix (f ∘ Sum.inr) id := by
      rw [hid, Matrix.mul_one]
    _ = P.submatrix id f * C.submatrix f id := by
      ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, submatrix_apply,
        Function.comp_apply]
    _ = P * C := by rw [submatrix_mul_equiv, submatrix_id_id]

/-- Signed expansion across the two row blocks. Division-free and valid in
a commutative ring, in particular before any scalar specialization. -/
theorem blockDet (e : I ⊕ J ≃ D) (σ : Equiv.Perm (I ⊕ J))
    (P : Matrix I D R) (W : Matrix J D R) (C : Matrix D I R)
    (hid : C.submatrix (e ∘ σ ∘ Sum.inl) id = 1) (hW : W * C = 0) :
    (blockStack e P W).det = (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) *
      (W.submatrix id (e ∘ σ ∘ Sum.inr)).det * (P * C).det := by
  let f := σ.trans e
  let A := P.submatrix id (f ∘ Sum.inl)
  let B := P.submatrix id (f ∘ Sum.inr)
  let X := W.submatrix id (f ∘ Sum.inl)
  let Y := W.submatrix id (f ∘ Sum.inr)
  let T := C.submatrix (f ∘ Sum.inr) id
  let H := Matrix.fromBlocks (1 : Matrix I I R) 0 T (1 : Matrix J J R)
  have hp : A + B * T = P * C := splitChart P C f hid
  have hw : X + Y * T = 0 := (splitChart W C f hid).trans hW
  have he : (blockStack e P W).submatrix id σ = fromBlocks A B X Y := by
    ext (i | i) (j | j) <;> rfl
  have hH : H.det = 1 := by simp [H, det_fromBlocks_zero₁₂]
  have heq : (blockStack e P W).submatrix id σ * H = fromBlocks (P * C) B 0 Y := by
    rw [he]
    simp only [H, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
      zero_add, hp, hw]
  have h := congrArg Matrix.det heq
  rw [det_mul, hH, mul_one, det_permute', det_fromBlocks_zero₂₁] at h
  change _ = (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) * Y.det * (P * C).det
  rw [mul_assoc, mul_comm Y.det, ← h, ← mul_assoc]
  have hs : (↑(↑(Equiv.Perm.sign σ) : ℤ) : R) * ↑(↑(Equiv.Perm.sign σ) : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  rw [hs, one_mul]

omit [Fintype I] [DecidableEq I] [Fintype D] in
theorem emptyComplement [IsEmpty J] (W : Matrix J D R) (e : I ⊕ J ≃ D)
    (σ : Equiv.Perm (I ⊕ J)) :
    (W.submatrix id (e ∘ σ ∘ Sum.inr)).det = 1 :=
  Matrix.det_isEmpty

omit [Fintype D] in
/-- The scalar comparison sequence at one index, in the original column order. -/
noncomputable def blockDen (e : I ⊕ J ≃ D) (σ : Equiv.Perm (I ⊕ J))
    (d : ℂ) (W : Matrix J D ℂ) : ℂ :=
  (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * d ^ Fintype.card I *
    (W.submatrix id (e ∘ σ ∘ Sum.inr)).det

omit [Fintype D] in
theorem blockDen_ne_zero (e : I ⊕ J ≃ D) (σ : Equiv.Perm (I ⊕ J))
    {d : ℂ} {W : Matrix J D ℂ} (hd : d ≠ 0)
    (hw : (W.submatrix id (e ∘ σ ∘ Sum.inr)).det ≠ 0) : blockDen e σ d W ≠ 0 := by
  have hs : (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (Equiv.Perm.sign σ).ne_zero
  exact mul_ne_zero (mul_ne_zero hs (pow_ne_zero _ hd)) hw

/-- Normalization in any target ring, keeping all chart data on the right. -/
theorem blockDetMap (f : ℂ →+* R) (e : I ⊕ J ≃ D) (σ : Equiv.Perm (I ⊕ J))
    (P : Matrix I D R) (W : Matrix J D ℂ) (C : Matrix D I ℂ) {d : ℂ}
    (hid : C.submatrix (e ∘ σ ∘ Sum.inl) id = 1) (hW : W * C = 0)
    (hd : d ≠ 0) (hw : (W.submatrix id (e ∘ σ ∘ Sum.inr)).det ≠ 0) :
    f (blockDen e σ d W)⁻¹ * (blockStack e P (W.map f)).det =
      (f d⁻¹ • P * C.map f).det := by
  have hi : (C.map f).submatrix (e ∘ σ ∘ Sum.inl) id = 1 := by
    change (C.submatrix _ id).map f = _
    rw [hid]
    exact f.mapMatrix.map_one
  have hc : W.map f * C.map f = 0 := by
    rw [← Matrix.map_mul, hW]
    ext; simp
  have hs : (↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast (Equiv.Perm.sign σ).ne_zero
  have h : (blockDen e σ d W)⁻¹ *
      ((↑(↑(Equiv.Perm.sign σ) : ℤ) : ℂ) * (W.submatrix id (e ∘ σ ∘ Sum.inr)).det) =
      d⁻¹ ^ Fintype.card I := by
    unfold blockDen
    field_simp
    rw [← mul_pow, one_div, mul_inv_cancel₀ hd, one_pow]
  rw [blockDet e σ P _ _ hi hc, Matrix.smul_mul, Matrix.det_smul, ← mul_assoc]
  have hf := congrArg f h
  simp only [map_mul, map_pow, map_intCast, RingHom.map_det] at hf
  rw [← hf]
  rfl

theorem blockDet_numeric (e : I ⊕ J ≃ D) (σ : Equiv.Perm (I ⊕ J))
    (P : Matrix I D ℂ) (W : Matrix J D ℂ) (C : Matrix D I ℂ) {d : ℂ}
    (hid : C.submatrix (e ∘ σ ∘ Sum.inl) id = 1) (hW : W * C = 0)
    (hd : d ≠ 0) (hw : (W.submatrix id (e ∘ σ ∘ Sum.inr)).det ≠ 0) :
    (blockStack e P W).det / blockDen e σ d W = (d⁻¹ • P * C).det := by
  rw [div_eq_inv_mul]
  exact blockDetMap (RingHom.id ℂ) e σ P W C hid hW hd hw

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra k ℂ]

theorem blockDet_formal (e : I ⊕ J ≃ D) (σ : Equiv.Perm (I ⊕ J))
    (P : Matrix I D (Ω ⊗[k] ℂ)) (W : Matrix J D ℂ) (C : Matrix D I ℂ) {d : ℂ}
    (hid : C.submatrix (e ∘ σ ∘ Sum.inl) id = 1) (hW : W * C = 0)
    (hd : d ≠ 0) (hw : (W.submatrix id (e ∘ σ ∘ Sum.inr)).det ≠ 0) :
    ((1 : Ω) ⊗ₜ[k] (blockDen e σ d W)⁻¹) *
      (blockStack e P (rightMatrix k Ω W)).det =
      (normalizeRight P d * rightMatrix k Ω C).det :=
  blockDetMap (Algebra.TensorProduct.includeRight : ℂ →ₐ[k] Ω ⊗[k] ℂ).toRingHom
    e σ P W C hid hW hd hw

end OrbitProof
