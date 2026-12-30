module

public import OrbitProof.Pivot.Rank
import Mathlib.Tactic.Ring

/-!
# Simultaneous column selection

The same fixed matrix gives the numerator and the formal identity.
Only the formal identity is needed to prove the existence of the minor.
-/

@[expose] public section

open Matrix TensorProduct Filter Topology Asymptotics

namespace OrbitProof

variable {I W J D k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra k ℂ]

/-- The right copy of the chart. -/
noncomputable def rightMatrix (k Ω : Type*) [Field k] [Field Ω] [Algebra k Ω] [Algebra k ℂ]
    (C : Matrix D I ℂ) : Matrix D I (Ω ⊗[k] ℂ) :=
  C.map fun z => (1 : Ω) ⊗ₜ[k] z

/-- Right normalization leaves the left coefficients unchanged. -/
noncomputable def normalizeRight (P : Matrix I D (Ω ⊗[k] ℂ)) (b : ℂ) :
    Matrix I D (Ω ⊗[k] ℂ) :=
  ((1 : Ω) ⊗ₜ[k] b⁻¹) • P

theorem TensorTendsto.mul_rightMatrix [Fintype D]
    {P : ℕ → Matrix I D (Ω ⊗[k] ℂ)} {P₀ : Matrix I D (Ω ⊗[k] ℂ)}
    {C : ℕ → Matrix D W ℂ} {C₀ : Matrix D W ℂ}
    (hP : ∀ i d, TensorTendsto (fun n => P n i d) (P₀ i d))
    (hC : ∀ d l, Tendsto (fun n => C n d l) atTop (𝓝 (C₀ d l))) (i : I) (l : W) :
    TensorTendsto (fun n => (P n * rightMatrix k Ω (C n)) i l)
      ((P₀ * rightMatrix k Ω C₀) i l) := by
  simp only [Matrix.mul_apply, rightMatrix, Matrix.map_apply]
  apply TensorTendsto.sum
  exact fun d _ => (hP i d).mul (.tmul 1 (hC d l))

theorem TensorTendsto.det [Fintype I] [DecidableEq I]
    {P : ℕ → Matrix I I (Ω ⊗[k] ℂ)} {P₀ : Matrix I I (Ω ⊗[k] ℂ)}
    (hP : ∀ i d, TensorTendsto (fun n => P n i d) (P₀ i d)) :
    TensorTendsto (fun n => (P n).det) P₀.det := by
  simp only [Matrix.det_apply']
  apply TensorTendsto.sum
  intro σ _
  exact (TensorTendsto.const _).mul (TensorTendsto.prod _ fun _ _ => hP _ _)

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype W] [DecidableEq W] [IsDomain (Ω ⊗[k] ℂ)]
  {w : W → ℕ → ℂ} {u : J → ℕ → ℂ} {b : ℕ → ℂ} {Q : Matrix (I × W) J Ω}

/-- One subsequence for all the rows and columns at a given embedding. -/
theorem pivotProduct (S : Scales k w)
    {C : ℕ → Matrix J I ℂ} {C₀ : Matrix J I ℂ}
    {M : ℕ → Matrix I I (Ω ⊗[k] ℂ)} {M₀ : Matrix I I (Ω ⊗[k] ℂ)}
    (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hC : ∀ j t, Tendsto (fun n => C n j t) atTop (𝓝 (C₀ j t)))
    (hM : ∀ i t, TensorTendsto (fun n => M n i t) (M₀ i t))
    (hdet : M₀.det ≠ 0)
    (hrow : ∀ᶠ n in atTop, ∀ i l t, ∑ j, Q (i, l) j ⊗ₜ[k] (u j n * C n j t) =
      ((1 : Ω) ⊗ₜ[k] (b n * w l n)) * M n i t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : (I × W) ↪ J,
      (Q.submatrix id f).det ≠ 0 ∧ (replaceRows Q f).det ≠ 0 ∧
      ∀ i l, (S.denom b l ∘ φ) =O[atTop] (u (f (i,l)) ∘ φ) ∧
        (fun n => b (φ n) * w l (φ n)) =O[atTop] (u (f (i,l)) ∘ φ) := by
  obtain ⟨φ, hφ, hcomp⟩ := compareSubseq (Finset.univ : Finset (W × J))
    (fun p => S.denom b p.1) (fun p => u p.2)
  have hr := pivotPrefix S hb hC hM hdet hrow hφ (fun l j => hcomp (l,j) (Finset.mem_univ _))
  obtain ⟨f, hf, hm, hd⟩ := hr.select
  refine ⟨φ, hφ, f, hm, hd, fun i l => ?_⟩
  have ho := S.isBigO_of_allowed hφ (i := l) (hf (i,l))
  exact ⟨ho, ((S.isBigO_values b l).comp_tendsto hφ.tendsto_atTop).trans ho⟩

/-- Column selection from the unnormalized tensor identity on a moving chart.
The map j↦a j specifies which chart row multiplies a given column. -/
theorem pivot [Fintype D] (S : Scales k w) (a : J → D)
    {C : ℕ → Matrix D I ℂ} {C₀ : Matrix D I ℂ}
    {P : ℕ → Matrix I D (Ω ⊗[k] ℂ)} {P₀ : Matrix I D (Ω ⊗[k] ℂ)}
    (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hC : ∀ j t, Tendsto (fun n => C n j t) atTop (𝓝 (C₀ j t)))
    (hP : ∀ i d, TensorTendsto (fun n => normalizeRight (P n) (b n) i d) (P₀ i d))
    (hdet : (P₀ * rightMatrix k Ω C₀).det ≠ 0)
    (hrow : ∀ᶠ n in atTop, ∀ i l t, ∑ j, Q (i, l) j ⊗ₜ[k] (u j n * C n (a j) t) =
      ((1 : Ω) ⊗ₜ[k] w l n) * (P n * rightMatrix k Ω (C n)) i t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : (I × W) ↪ J,
      (Q.submatrix id f).det ≠ 0 ∧ (replaceRows Q f).det ≠ 0 ∧
      ∀ i l, (S.denom b l ∘ φ) =O[atTop] (u (f (i,l)) ∘ φ) ∧
        (fun n => b (φ n) * w l (φ n)) =O[atTop] (u (f (i,l)) ∘ φ) := by
  refine pivotProduct S (C := fun n => (C n).submatrix a id) (C₀ := C₀.submatrix a id)
    (M := fun n => normalizeRight (P n) (b n) * rightMatrix k Ω (C n))
    hb (fun j t => hC (a j) t)
    (TensorTendsto.mul_rightMatrix (P := fun n => normalizeRight (P n) (b n)) hP hC)
    hdet ?_
  filter_upwards [hb, hrow] with n hbn hr
  intro i l t
  simp only [submatrix_apply, id_eq, hr, normalizeRight, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [mul_comm (b n), mul_assoc, mul_inv_cancel₀ hbn, mul_one]

end OrbitProof
