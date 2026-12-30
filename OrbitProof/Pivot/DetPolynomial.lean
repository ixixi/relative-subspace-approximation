module

public import OrbitProof.Pivot.BlockDet
public import OrbitProof.Orbit.Polynomial
public import OrbitProof.Estimates.ScalarSpec

/-!
# Bidegree of the stacked determinant

The variables of every polynomial are exactly the two auxiliary blocks.
A representation holds on a common tail, so that representatives of the
moving relations can be used without evaluating the whole field of germs.
-/

@[expose] public noncomputable section

open Matrix TensorProduct Filter Topology MvPolynomial

namespace OrbitProof

variable {K : IntermediateField ℚ ℂ} {Ω : IntermediateField k ℂ}
  {Y Z I J D A : Type}

/-- A finite list of fixed left coefficients and bounded polynomials in the
right variables. No integrality or size condition is imposed on the values. -/
def TensorPolynomial (ξ : ℕ → Y ⊕ Z → K) (d u : ℕ) (P : ℕ → Ω ⊗[k] ℂ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (c : A → Ω) (p : A → MvPolynomial (Y ⊕ Z) K),
    (∀ a, BiBound d u (p a)) ∧
      ∀ᶠ n in atTop, P n = ∑ a, c a ⊗ₜ[k] (eval (ξ n) (p a) : ℂ)

namespace TensorPolynomial

variable {ξ : ℕ → Y ⊕ Z → K} {d u d' u' : ℕ} {P Q : ℕ → Ω ⊗[k] ℂ}

theorem single (c : Ω) {p : MvPolynomial (Y ⊕ Z) K} (hp : BiBound d u p) :
    TensorPolynomial ξ d u (fun n => c ⊗ₜ[k] (eval (ξ n) p : ℂ)) :=
  ⟨Unit, inferInstance, fun _ => c, fun _ => p, fun _ => hp, by simp⟩

theorem const (c : Ω) :
    TensorPolynomial ξ d u (fun _ => (algebraMap Ω (Ω ⊗[k] ℂ)) c) := by
  simpa only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, map_one, OneMemClass.coe_one] using
      (single (ξ := ξ) (d := d) (u := u) c BiBound.one)

theorem intCast (z : ℤ) :
    TensorPolynomial ξ d u (fun _ => (z : Ω ⊗[k] ℂ)) := by
  simpa only [map_intCast] using (const (ξ := ξ) (d := d) (u := u) (z : Ω))

theorem add (hp : TensorPolynomial ξ d u P) (hq : TensorPolynomial ξ d u Q) :
    TensorPolynomial ξ d u (fun n => P n + Q n) := by
  obtain ⟨A, _, c, p, hd, hp⟩ := hp
  obtain ⟨B, _, t, q, he, hq⟩ := hq
  refine ⟨A ⊕ B, inferInstance, Sum.elim c t, Sum.elim p q, ?_, ?_⟩
  · rintro (a | b)
    · exact hd a
    · exact he b
  · filter_upwards [hp, hq] with n hn hm
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hn, hm]

theorem mul (hp : TensorPolynomial ξ d u P) (hq : TensorPolynomial ξ d' u' Q) :
    TensorPolynomial ξ (d + d') (u + u') (fun n => P n * Q n) := by
  obtain ⟨A, _, c, p, hd, hp⟩ := hp
  obtain ⟨B, _, t, q, he, hq⟩ := hq
  refine ⟨A × B, inferInstance, fun a => c a.1 * t a.2, fun a => p a.1 * q a.2,
    fun a => (hd _).mul (he _), ?_⟩
  filter_upwards [hp, hq] with n hn hm
  simp only [hn, hm, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, map_mul, MulMemClass.coe_mul]
  rw [Finset.sum_comm]

theorem sum (s : Finset A) (f : A → ℕ → Ω ⊗[k] ℂ)
    (hf : ∀ i, TensorPolynomial ξ d u (f i)) :
    TensorPolynomial ξ d u (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (intCast (Ω := Ω) (ξ := ξ) (d := d) (u := u) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

theorem prod (s : Finset A) (f : A → ℕ → Ω ⊗[k] ℂ) (D U : A → ℕ)
    (hf : ∀ i, TensorPolynomial ξ (D i) (U i) (f i)) :
    TensorPolynomial ξ (∑ i ∈ s, D i) (∑ i ∈ s, U i) (fun n => ∏ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (intCast (Ω := Ω) (ξ := ξ) (d := 0) (u := 0) 1)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (hf i).mul ih

theorem det [Fintype I] [DecidableEq I] (M : ℕ → Matrix I I (Ω ⊗[k] ℂ)) (D U : I → ℕ)
    (h : ∀ i j, TensorPolynomial ξ (D i) (U i) (fun n => M n i j)) :
    TensorPolynomial ξ (∑ i, D i) (∑ i, U i) (fun n => (M n).det) := by
  have hdet (n : ℕ) : (M n).det =
      ∑ σ : Equiv.Perm I, (↑(↑(Equiv.Perm.sign σ) : ℤ) : Ω ⊗[k] ℂ) *
        ∏ i, M n i (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    simp only [Matrix.transpose_apply]
  simp_rw [hdet]
  apply sum
  intro σ
  have hp := prod Finset.univ (fun i n => M n i (σ i)) D U (fun i => h i (σ i))
  simpa only [zero_add] using
    (intCast (ξ := ξ) (d := 0) (u := 0) (Ω := Ω) (↑(Equiv.Perm.sign σ) : ℤ)).mul hp

theorem stacked [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ⊕ J ≃ D) {M : ℕ → Matrix I D (Ω ⊗[k] ℂ)} {W : ℕ → Matrix J D ℂ}
    (hm : ∀ i j, TensorPolynomial ξ d u (fun n => M n i j))
    (hw : ∀ i j, TensorPolynomial ξ d' u' (fun n => (1 : Ω) ⊗ₜ[k] W n i j)) :
    TensorPolynomial ξ (Fintype.card I * d + Fintype.card J * d')
      (Fintype.card I * u + Fintype.card J * u')
      (fun n => (blockStack e (M n) (rightMatrix k Ω (W n))).det) := by
  have hh := det (ξ := ξ) (fun n => blockStack e (M n) (rightMatrix k Ω (W n)))
    (Sum.elim (fun _ => d) (fun _ => d')) (Sum.elim (fun _ => u) (fun _ => u'))
    (by
      rintro (i | i) j
      · exact hm i (e j)
      · exact hw i (e j))
  simpa [Fintype.sum_sum_type] using hh

end TensorPolynomial

/-- Numerical multiplication of the two factors. No injectivity is asserted. -/
def tensorValue (Ω : IntermediateField k ℂ) : (Ω ⊗[k] ℂ) →+* ℂ :=
  (Algebra.TensorProduct.lift Ω.val (AlgHom.id k ℂ) (fun _ _ => Commute.all ..)).toRingHom

@[simp] theorem tensorValue_tmul (x : Ω) (z : ℂ) :
    tensorValue Ω (x ⊗ₜ[k] z) = (x : ℂ) * z := rfl

private theorem ringMap_sum {R A : Type} [CommRing R] [Fintype A] (e : R →+* ℂ) (x : A → R) :
    e (∑ i, x i) = ∑ i, e (x i) := map_sum e _ _

open NumberField

/-- Use the scalar estimate with the list extracted from a tensor polynomial.
The choice of η precedes the second block, the list, the normalizer and the
limiting tensor. -/
theorem ScalarBound.tensor (hs : ScalarBound Ω)
    (K : IntermediateField ℚ ℂ) [NumberField K] [IsGalois ℚ K]
    (Y : Type) [Finite Y] (d m : ℕ) (hm : 0 < m) (θ : ℝ) (ht : 0 < θ) :
    ∃ η : ℝ, 0 < η ∧
    ∀ (Z : Type) [Finite Z] (u : ℕ) (N : ℕ → ℝ) (y : ℕ → Y → K) (z : ℕ → Z → K)
      (b : ℕ → ℂ) (P : ℕ → Ω ⊗[k] ℂ) (L : Ω ⊗[k] ℂ),
      TensorPolynomial (fun n => Sum.elim (y n) (z n)) d u P →
      Tendsto N atTop atTop →
      (∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y n i : ℂ) ≤ η * N n) →
      (∀ j, IsAux m N (fun n => (z n j : ℂ))) →
      (∀ᶠ n in atTop, b n ≠ 0) → L ≠ 0 →
      TensorTendsto (fun n => ((1 : Ω) ⊗ₜ[k] (b n)⁻¹) * P n) L →
      (∀ᶠ n in atTop, ‖tensorValue Ω (P n) / b n‖ ≤ Real.exp (-θ * N n)) → False := by
  obtain ⟨η, hη, he⟩ := hs K Y d m hm θ ht
  refine ⟨η, hη, ?_⟩
  intro Z _ u N y z b P L hp hN hy hz hb hl hlim hnum
  obtain ⟨A, _, c, p, hdeg, hrep⟩ := hp
  refine he Z u A p c N y z b L hdeg hN hy hz hb hl (hlim.congr ?_) ?_
  · filter_upwards [hrep] with n hn
    simp only [hn, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, div_eq_inv_mul]
  · filter_upwards [hrep, hnum, hb] with n hn he' hb'
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hb'), mul_comm] at he'
    rw [hn, ringMap_sum] at he'
    exact he'

end OrbitProof
