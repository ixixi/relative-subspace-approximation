module

public import OrbitProof.Pivot.Pivot
import Mathlib.Tactic.Ring

/-!
# From ground-field expansions to formal rows

First expand a product in the higher space, then multiply by a coordinate
and expand in the block basis. Only after both operations do we use the
left coefficients. The *same* matrix appears in both identities.
-/

@[expose] public section

open Matrix TensorProduct Filter Topology Asymptotics

namespace OrbitProof

variable {I W J D A k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [Algebra k ℂ]

/-- Collect the left coefficient after expanding over the ground field. -/
noncomputable def collect [Fintype A] (c : A → Ω) (p : A → J → k) (j : J) : Ω :=
  ∑ a, p a j • c a

theorem collect_tensor [Fintype A] [Fintype J] (c : A → Ω) (p : A → J → k)
    (u : J → ℂ) (v : A → ℂ) (hp : ∀ a, ∑ j, p a j • u j = v a) :
    ∑ j, collect c p j ⊗ₜ[k] u j = ∑ a, c a ⊗ₜ[k] v a := by
  simp only [collect, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
  rw [Finset.sum_comm]
  simp only [← TensorProduct.tmul_sum, hp]

theorem collect_eval [Fintype A] [Fintype J] (e : Ω →ₐ[k] ℂ) (c : A → Ω) (p : A → J → k)
    (u : J → ℂ) (v : A → ℂ) (hp : ∀ a, ∑ j, p a j • u j = v a) :
    ∑ j, e (collect c p j) * u j = ∑ a, e (c a) * v a := by
  simp only [collect, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, ← mul_smul_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hp]

/-- Composition of the two ground-field coefficient arrays. -/
theorem composeExpansion {B : Type*} [Fintype B] [Fintype J] (p : B → k)
    (q : B → J → k) (u : J → ℂ) (v : B → ℂ) (z a : ℂ)
    (hp : ∑ i, p i • v i = z) (hq : ∀ i, ∑ j, q i j • u j = v i * a) :
    ∑ j, (∑ i, p i * q i j) • u j = z * a := by
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, hq, ← smul_mul_assoc, ← Finset.sum_mul, hp]

variable [Fintype A] [Fintype D] [Fintype J]

/-- The formal coefficient matrix of the lower-degree polynomials. -/
noncomputable def formalRows (c : I → D → A → Ω) (f : I → D → A → ℕ → ℂ)
    (n : ℕ) : Matrix I D (Ω ⊗[k] ℂ) :=
  Matrix.of (fun i d => ∑ a, c i d a ⊗ₜ[k] f i d a n)

/-- The fixed row matrix, expressed in the block basis. -/
noncomputable def expandedRows (c : I → D → A → Ω) (p : I → W → D → A → J → k) :
    Matrix (I × W) J Ω :=
  Matrix.of fun r => collect (fun x : D × A => c r.1 x.1 x.2)
    (fun x => p r.1 r.2 x.1 x.2)

theorem tensorRows (e : Ω →ₐ[k] ℂ)
    (c : I → D → A → Ω) (f : I → D → A → ℕ → ℂ) (p : I → W → D → A → J → k)
    (a : J → D) (u : J → ℕ → ℂ) (w : W → ℕ → ℂ)
    (x : D → ℕ → ℂ) (C : ℕ → Matrix D I ℂ)
    (hval : ∀ᶠ n in atTop, ∀ i l d α,
      ∑ j, p i l d α j • (u j n * x (a j) n) = w l n * f i d α n * x d n)
    (hchart : ∀ᶠ n in atTop, ∀ i l d α t,
      ∑ j, p i l d α j • (u j n * C n (a j) t) = w l n * f i d α n * C n d t) :
    (∀ᶠ n in atTop, ∀ i l,
      ∑ j, e (expandedRows c p (i,l) j) * (u j n * x (a j) n) =
        w l n * ∑ d, (∑ α, e (c i d α) * f i d α n) * x d n) ∧
    (∀ᶠ n in atTop, ∀ i l t,
      ∑ j, expandedRows c p (i,l) j ⊗ₜ[k] (u j n * C n (a j) t) =
        ((1 : Ω) ⊗ₜ[k] w l n) * (formalRows (k := k) c f n * rightMatrix k Ω (C n)) i t) := by
  constructor
  · filter_upwards [hval] with n hn
    intro i l
    refine (collect_eval e (fun y : D × A => c i y.1 y.2)
      (fun y => p i l y.1 y.2) _ _ (fun y => hn i l y.1 y.2)).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun α _ => by ring
  · filter_upwards [hchart] with n hn
    intro i l t
    refine (collect_tensor (fun y : D × A => c i y.1 y.2)
      (fun y => p i l y.1 y.2) _ _ (fun y => hn i l y.1 y.2 t)).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, formalRows, Matrix.of_apply, rightMatrix, Matrix.map_apply,
      Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul, mul_assoc]


omit [Fintype D] in
/-- Scalar specialization. The comparison factors carry no height assumption.
All expansions here are over the original ground field. -/
theorem scalarPivot [IsDomain (Ω ⊗[k] ℂ)] [Fintype W] [DecidableEq W] [DecidableEq J]
    (e : Ω →ₐ[k] ℂ) (c : A → Ω) (f : A → ℕ → ℂ)
    (u : J → ℕ → ℂ) {w : W → ℕ → ℂ} (S : Scales k w)
    (p : W → A → J → k) (hp : ∀ᶠ n in atTop, ∀ l a, ∑ j, p l a j • u j n = w l n * f a n)
    {b : ℕ → ℂ} (hb : ∀ᶠ n in atTop, b n ≠ 0)
    {P : Ω ⊗[k] ℂ} (hP : P ≠ 0)
    (hlim : TensorTendsto (fun n => ∑ a, c a ⊗ₜ[k] (f a n / b n)) P) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (Q : Matrix (Unit × W) J Ω) (g : (Unit × W) ↪ J),
      (Q.submatrix id g).det ≠ 0 ∧ (replaceRows Q g).det ≠ 0 ∧
      (∀ l, (fun n => b (φ n) * w l (φ n)) =O[atTop] (u (g ((),l)) ∘ φ)) ∧
      ∀ᶠ n in atTop, ∀ l, ∑ j, e (Q ((),l) j) * u j n = w l n * ∑ a, e (c a) * f a n := by
  let Q : Matrix (Unit × W) J Ω := Matrix.of fun r => collect c (p r.2)
  let C : Matrix J Unit ℂ := Matrix.of fun _ _ => 1
  let M (n : ℕ) : Matrix Unit Unit (Ω ⊗[k] ℂ) :=
    Matrix.of fun _ _ => ∑ a, c a ⊗ₜ[k] (f a n / b n)
  let L : Matrix Unit Unit (Ω ⊗[k] ℂ) := Matrix.of fun _ _ => P
  have hd : L.det ≠ 0 := by simpa [Matrix.det_unique, L] using hP
  have hr : ∀ᶠ n in atTop, ∀ i l t, ∑ j, Q (i, l) j ⊗ₜ[k] (u j n * C j t) =
      ((1 : Ω) ⊗ₜ[k] (b n * w l n)) * M n i t := by
    filter_upwards [hp, hb] with n hn hbn
    intro i l t
    simp only [Q, C, M, Matrix.of_apply, mul_one]
    rw [collect_tensor c (p l) (fun j => u j n) _ (hn l), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm (b n), mul_assoc,
      mul_div_cancel₀ _ hbn]
  obtain ⟨φ, hφ, g, hm, hdet, ho⟩ := pivotProduct S (C := fun _ => C) (C₀ := C)
    (M := M) (M₀ := L) hb (fun _ _ => tendsto_const_nhds) (fun _ _ => hlim) hd hr
  refine ⟨φ, hφ, Q, g, hm, hdet, fun l => (ho () l).2, ?_⟩
  filter_upwards [hp] with n hn
  intro l
  refine (collect_eval e c (p l) (fun j => u j n) _ (hn l)).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

end OrbitProof
