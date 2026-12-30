module

public import OrbitProof.Pivot.Selection
public import OrbitProof.Pivot.Comparison
public import OrbitProof.Pivot.Limit
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Ring

/-!
# The fixed left kernel argument

The limiting square matrix is the product of the normalized formal rows
with the chart. Column factors converge separately. The normalizing sequence
is only required to be nonzero on a tail.
-/

@[expose] public section

open Matrix TensorProduct Filter Topology Asymptotics

namespace OrbitProof

variable {I W J k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra k ℂ]
  [Fintype I] [Fintype W] [Fintype J] [DecidableEq I]

namespace Scales

variable {w : W → ℕ → ℂ} (S : Scales k w)

/-- The leading group evaluated inside the formal tensor product. -/
noncomputable def leading (h : ℕ) (ρ : W → Ω) : Ω ⊗[k] ℂ :=
  ∑ j, ρ j ⊗ₜ[k] (if S.level j = h then S.lim j else 0)

theorem leading_ne_zero {ρ : W → Ω} {l : W} (hl : ρ l ≠ 0) :
    S.leading (S.level l) ρ ≠ 0 := by
  classical
  intro hz
  let A := {i // S.level i = S.level l}
  have hli := Module.Flat.linearIndependent_one_tmul (S := Ω) (S.indep (S.level l))
  have eq : ∑ i : A, ρ i • ((1 : Ω) ⊗ₜ[k] S.lim i) = S.leading (S.level l) ρ := by
    unfold leading
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro i hi
      have h : S.level i ≠ S.level l := fun hh => hi ⟨⟨i, hh⟩, rfl⟩
      simp [h]
    · intro i
      simp [i.property, TensorProduct.smul_tmul']
  exact hl (Fintype.linearIndependent_iff.mp hli (fun i => ρ i) (eq.trans hz) ⟨l, rfl⟩)

theorem leading_limit {ρ : W → Ω} {l : W}
    (hl : ∀ j, ρ j ≠ 0 → S.level l ≤ S.level j) :
    TensorTendsto (fun n => ∑ j, ρ j ⊗ₜ[k] (w j n / (S.size (S.level l) n : ℂ)))
      (S.leading (S.level l) ρ) := by
  unfold leading
  apply TensorTendsto.sum
  intro j _
  by_cases hr : ρ j = 0
  · simp only [hr, zero_tmul]
    exact TensorTendsto.const 0
  apply TensorTendsto.tmul
  rcases (hl j hr).eq_or_lt with he | hlt
  · simpa [he] using S.conv j
  · rw [ite_eq_right hlt.ne']
    have h := (S.conv j).mul (S.sep l j hlt).tendsto_div_nhds_zero
    rw [mul_zero] at h
    apply h.congr'
    apply Eventually.of_forall
    intro n
    exact div_mul_div_cancel₀ (Complex.ofReal_ne_zero.mpr (S.pos _ n).ne')

end Scales

omit [DecidableEq I] in
/-- Multiply the row identities by fixed left coefficients and divide by a
common right denominator. No scalar evaluation of a tensor is used. -/
private theorem combineRows
    (Q : Matrix (I × W) J Ω) (u : J → ℂ) (C : J → ℂ)
    (w : W → ℂ) (M : I → Ω ⊗[k] ℂ) (b s : ℂ) (hb : b ≠ 0)
    (hrow : ∀ i l, ∑ j, Q (i, l) j ⊗ₜ[k] (u j * C j) =
      ((1 : Ω) ⊗ₜ[k] (b * w l)) * M i) (ρ : I × W → Ω) :
    ∑ j, (ρ ᵥ* Q) j ⊗ₜ[k] (u j / (b * s) * C j) =
      ∑ i, (∑ l, ρ (i, l) ⊗ₜ[k] (w l / s)) * M i := by
  simp only [vecMul, dotProduct, TensorProduct.sum_tmul]
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  calc
    _ = (ρ (i, l) ⊗ₜ[k] (b * s)⁻¹) *
        (∑ j, Q (i, l) j ⊗ₜ[k] (u j * C j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      congr 1
      ring
    _ = _ := by
      rw [hrow, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have h : (b * s)⁻¹ * (b * w l) = w l / s := by
        rw [_root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hb, div_eq_inv_mul]
      rw [h]

variable {Q : Matrix (I × W) J Ω} {u : J → ℕ → ℂ} {C : ℕ → Matrix J I ℂ}
  {C₀ : Matrix J I ℂ} {w : W → ℕ → ℂ} {b : ℕ → ℂ}
  {M : ℕ → Matrix I I (Ω ⊗[k] ℂ)} {M₀ : Matrix I I (Ω ⊗[k] ℂ)}

theorem pivotPrefix [IsDomain (Ω ⊗[k] ℂ)]
    (S : Scales k w) (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hC : ∀ j t, Tendsto (fun n => C n j t) atTop (𝓝 (C₀ j t)))
    (hM : ∀ i t, TensorTendsto (fun n => M n i t) (M₀ i t))
    (hdet : M₀.det ≠ 0)
    (hrow : ∀ᶠ n in atTop, ∀ i l t, ∑ j, Q (i, l) j ⊗ₜ[k] (u j n * C n j t) =
      ((1 : Ω) ⊗ₜ[k] (b n * w l n)) * M n i t)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hcomp : ∀ l j, (S.denom b l ∘ φ) =O[atTop] (u j ∘ φ) ∨
      (u j ∘ φ) =o[atTop] (S.denom b l ∘ φ)) :
    PrefixRank Q (fun p => S.level p.2) (S.allowed b u φ) := by
  classical
  intro h ρ hs hz
  by_contra hρ
  let support := Finset.univ.filter fun p => ρ p ≠ 0
  have hp : support.Nonempty := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hρ
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
  obtain ⟨⟨i₀, l⟩, hlead, hmin⟩ := Finset.exists_min_image support
    (fun p => S.level p.2) hp
  have hl : ρ (i₀, l) ≠ 0 := (Finset.mem_filter.mp hlead).2
  have hlev : S.level l ≤ h := le_of_not_gt fun h' => hl (hs _ h')
  let γ : I → Ω ⊗[k] ℂ := fun i => S.leading (S.level l) (fun a => ρ (i, a))
  have hγ : γ i₀ ≠ 0 := S.leading_ne_zero (ρ := fun a => ρ (i₀, a)) hl
  have hker : γ ᵥ* M₀ = 0 := by
    funext t
    have hr : TensorTendsto (fun n =>
        ∑ i, (∑ a, ρ (i, a) ⊗ₜ[k] (w a (φ n) / (S.size (S.level l) (φ n) : ℂ))) *
          M (φ n) i t) ((γ ᵥ* M₀) t) := by
      unfold vecMul dotProduct
      apply TensorTendsto.sum
      intro i _
      refine TensorTendsto.mul ?_ ((hM i t).comp hφ.tendsto_atTop)
      refine (S.leading_limit (ρ := fun a => ρ (i, a)) (l := l) ?_).comp hφ.tendsto_atTop
      exact fun a ha => hmin (i, a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
    have hlhs : TensorTendsto (fun n =>
        ∑ j, (ρ ᵥ* Q) j ⊗ₜ[k] (u j (φ n) / S.denom b l (φ n) * C (φ n) j t)) 0 := by
      have hzero : (0 : Ω ⊗[k] ℂ) = ∑ _ : J, (0 : Ω ⊗[k] ℂ) := by simp
      conv_rhs => rw [hzero]
      apply TensorTendsto.sum
      intro j _
      by_cases hj : j ∈ S.allowed b u φ h
      · simp only [hz j hj, zero_tmul]
        exact TensorTendsto.const 0
      · have ho := (hcomp l j).resolve_left (fun he => hj ⟨l, hlev, he⟩)
        have hv := ho.tendsto_div_nhds_zero.mul ((hC j t).comp hφ.tendsto_atTop)
        rw [zero_mul] at hv
        simpa only [tmul_zero, Function.comp_apply] using TensorTendsto.tmul (k := k) ((ρ ᵥ* Q) j) hv
    apply (hr.congr _).unique hlhs
    filter_upwards [hφ.tendsto_atTop.eventually hb, hφ.tendsto_atTop.eventually hrow]
      with n hbn hrn
    exact (combineRows Q (fun j => u j (φ n)) (fun j => C (φ n) j t)
      (fun a => w a (φ n)) (fun i => M (φ n) i t) (b (φ n))
      (S.size (S.level l) (φ n)) hbn (fun i a => hrn i a t) ρ).symm
  exact hγ (congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet hker) i₀)

end OrbitProof
