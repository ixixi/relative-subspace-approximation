module

public import OrbitProof.RealPlanes.Germ
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Determinants of matrices of germs -/

public noncomputable section

namespace OrbitProof.RealDescent

open Filter Matrix

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]

private theorem eventually_ne {t : ℕ → ℂ} (h : IsUnit (↑t : SeqRing ℂ)) :
    ∀ᶠ n in atTop, t n ≠ 0 := by
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp h
  induction w using Germ.inductionOn with
  | _ g =>
    have he : (fun n => t n * g n) =ᶠ[atTop] (fun _ => (1 : ℂ)) := Germ.coe_eq.mp hw
    filter_upwards [he] with n hn
    exact left_ne_zero_of_mul_eq_one hn

omit [Fintype D] in
theorem eventually_minor {A : Type} [Field A] (V : Matrix D I A) (σ : A →+* SeqRing ℂ)
    (Z : ℕ → Matrix D I ℂ)
    (hz : ∀ d i, (↑(fun n => Z n d i) : SeqRing ℂ) = σ (V d i))
    {f : I → D} (hf : (V.submatrix f id).det ≠ 0) :
    ∀ᶠ n in atTop, ((Z n).submatrix f id).det ≠ 0 := by
  let W : Matrix D I (ℕ → ℂ) := Matrix.of fun d i n => Z n d i
  let e := Germ.coeRingHom (atTop : Filter ℕ) (R := ℂ)
  have hunit : IsUnit (e (W.submatrix f id).det) := by
    have eq : (W.submatrix f id).map e = (V.submatrix f id).map σ := by
      ext i j
      exact hz _ _
    have hu := (isUnit_iff_ne_zero.mpr hf).map σ
    rw [RingHom.map_det] at hu ⊢
    change IsUnit ((W.submatrix f id).map e).det
    rw [eq]
    exact hu
  filter_upwards [eventually_ne hunit] with n hn
  intro h
  apply hn
  change (Pi.evalRingHom (fun _ : ℕ => ℂ) n) (W.submatrix f id).det = 0
  rw [RingHom.map_det]
  exact h

theorem eventually_product {A : Type} [Field A] (V : Matrix D I A) (σ : A →+* SeqRing ℂ)
    (Z : ℕ → Matrix D I ℂ)
    (hz : ∀ d i, (↑(fun n => Z n d i) : SeqRing ℂ) = σ (V d i))
    (U : Matrix I D ℂ)
    (h : (U.map (constant ℂ) * V.map σ).det = 0) :
    ∀ᶠ n in atTop, (U * Z n).det = 0 := by
  let W : Matrix D I (ℕ → ℂ) := Matrix.of fun d i n => Z n d i
  let T : Matrix I D (ℕ → ℂ) := Matrix.of fun i d _ => U i d
  let e := Germ.coeRingHom (atTop : Filter ℕ) (R := ℂ)
  have he : e (T * W).det = 0 := by
    rw [RingHom.map_det]
    change ((T * W).map e).det = 0
    have eq : W.map e = V.map σ := by ext d i; exact hz _ _
    rw [Matrix.map_mul, eq]
    exact h
  have he' : (T * W).det =ᶠ[atTop] (fun _ => (0 : ℂ)) := Germ.coe_eq.mp he
  filter_upwards [he'] with n hn
  let ρ := Pi.evalRingHom (fun _ : ℕ => ℂ) n
  change ρ (T * W).det = 0 at hn
  rw [RingHom.map_det] at hn
  change ((T * W).map ρ).det = 0 at hn
  rw [Matrix.map_mul] at hn
  exact hn

end OrbitProof.RealDescent
