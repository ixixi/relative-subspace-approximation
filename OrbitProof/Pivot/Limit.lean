module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Analysis.Complex.Basic

/-!
# Limits with a finite set of left coefficients

A convergent tensor sequence is, on a tail, a finite sum with fixed left
coefficients and convergent complex right factors. Products may enlarge that
finite set. Uniqueness is proved by projection on a basis, with no appeal to
injectivity of numerical evaluation.
-/

@[expose] public section

open TensorProduct Filter Topology

namespace OrbitProof

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra k ℂ]

inductive TensorTendsto : (ℕ → Ω ⊗[k] ℂ) → Ω ⊗[k] ℂ → Prop where
  | tmul (c : Ω) {u : ℕ → ℂ} {x : ℂ} (h : Tendsto u atTop (𝓝 x)) :
    TensorTendsto (fun n => c ⊗ₜ[k] u n) (c ⊗ₜ[k] x)
  | add {f g : ℕ → Ω ⊗[k] ℂ} {x y : Ω ⊗[k] ℂ} (hf : TensorTendsto f x)
      (hg : TensorTendsto g y) : TensorTendsto (fun n => f n + g n) (x + y)
  | congr {f g : ℕ → Ω ⊗[k] ℂ} {x : Ω ⊗[k] ℂ} (hf : TensorTendsto f x)
      (h : f =ᶠ[atTop] g) : TensorTendsto g x

namespace TensorTendsto

variable {f g : ℕ → Ω ⊗[k] ℂ} {x y : Ω ⊗[k] ℂ}

theorem const (a : Ω ⊗[k] ℂ) : TensorTendsto (fun _ => a) a := by
  induction a using TensorProduct.inductionOn with
  | tmul u v => exact tmul u tendsto_const_nhds
  | add u v hu hv => exact hu.add hv

theorem comp (hf : TensorTendsto f x) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TensorTendsto (fun n => f (φ n)) x := by
  induction hf with
  | tmul c h => exact tmul c (h.comp hφ)
  | add _ _ ih jh => exact ih.add jh
  | congr _ h ih => exact ih.congr (h.comp_tendsto hφ)

theorem mul (hf : TensorTendsto f x) (hg : TensorTendsto g y) :
    TensorTendsto (fun n => f n * g n) (x * y) := by
  induction hf with
  | tmul c h =>
    induction hg with
    | tmul d h' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul]
      exact tmul (c * d) (h.mul h')
    | add _ _ ih jh => simp only [mul_add]; exact ih.add jh
    | congr _ he ih => exact ih.congr (he.mono fun _ e => congrArg _ e)
  | add _ _ ih jh => simp only [add_mul]; exact ih.add jh
  | congr _ he ih => exact ih.congr (he.mono fun _ e => congrArg (· * _) e)

theorem sum {ι : Type*} (s : Finset ι) {u : ℕ → ι → Ω ⊗[k] ℂ} {v : ι → Ω ⊗[k] ℂ}
    (h : ∀ i ∈ s, TensorTendsto (fun n => u n i) (v i)) :
    TensorTendsto (fun n => ∑ i ∈ s, u n i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem prod {ι : Type*} (s : Finset ι) {u : ℕ → ι → Ω ⊗[k] ℂ} {v : ι → Ω ⊗[k] ℂ}
    (h : ∀ i ∈ s, TensorTendsto (fun n => u n i) (v i)) :
    TensorTendsto (fun n => ∏ i ∈ s, u n i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sum_tmul {ι : Type*} [Fintype ι] (c : ι → Ω) {u : ℕ → ι → ℂ} {v : ι → ℂ}
    (h : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i))) :
    TensorTendsto (fun n => ∑ i, c i ⊗ₜ[k] u n i) (∑ i, c i ⊗ₜ[k] v i) :=
  sum (u := fun n i => c i ⊗ₜ[k] u n i) _ fun i _ => tmul (c i) (h i)

theorem coord {ι : Type*} (b : Module.Basis ι k Ω) (p : Unit × ι)
    (hf : TensorTendsto f x) :
    let B := (Module.Basis.singleton Unit ℂ).tensorProduct b
    let e := TensorProduct.comm k Ω ℂ
    Tendsto (fun n => B.repr (e (f n)) p) atTop (𝓝 (B.repr (e x) p)) := by
  obtain ⟨i, j⟩ := p
  dsimp only
  induction hf with
  | tmul c h =>
    simp only [TensorProduct.comm_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
      Module.Basis.singleton_repr, Algebra.smul_def]
    exact h.const_mul _
  | add _ _ ih jh =>
    simp only [map_add, Finsupp.add_apply]
    exact ih.add jh
  | congr _ he ih =>
    apply ih.congr'
    filter_upwards [he] with n hn
    rw [hn]

theorem unique (hf : TensorTendsto f x) (hg : TensorTendsto f y) : x = y := by
  let b := Module.Free.chooseBasis k Ω
  apply (TensorProduct.comm k Ω ℂ).injective
  apply ((Module.Basis.singleton Unit ℂ).tensorProduct b).ext_elem
  intro p
  exact tendsto_nhds_unique (hf.coord b p) (hg.coord b p)

end TensorTendsto
end OrbitProof
