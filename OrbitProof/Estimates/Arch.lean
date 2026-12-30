module

public import OrbitProof.Estimates.Escape
public import OrbitProof.Pivot.Selection

/-! # Accounting for the columns replaced at an archimedean place -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Real Finset Asymptotics
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

/-- Pass to a single subsequence for finitely many hereditary conditions. -/
theorem simultaneousSubsequence {V : Type} [Fintype V] (P : V → (ℕ → ℕ) → Prop)
    (mono : ∀ v φ ψ, P v φ → StrictMono ψ → P v (φ ∘ ψ))
    (step : ∀ v (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P v (φ ∘ ψ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ v, P v φ := by
  suffices ∀ s : Finset V, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ v ∈ s, P v φ by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert v s _ ih =>
    obtain ⟨φ, hφ, hp⟩ := ih
    obtain ⟨ψ, hψ, h⟩ := step v φ hφ
    exact ⟨φ ∘ ψ, hφ.comp hψ, fun u hu => (mem_insert.mp hu).elim
      (fun e => e.symm ▸ h) (fun h' => mono u φ ψ (hp u h') hψ)⟩

variable {K I J : Type} [Field K] [Fintype I] [Fintype J]
variable {Ω : IntermediateField k ℂ}

theorem mapped_rows [DecidableEq J] (A : Matrix J J Ω) (ha : A.det ≠ 0) :
    LinearIndependent ℂ (A.map Ω.val).row := by
  apply Matrix.linearIndependent_rows_of_isUnit
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  change (Ω.val.toRingHom.mapMatrix A).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero Ω.val.toRingHom).mpr ha

/-- The gain is indexed by rows, while its product is taken over columns.
The injection prevents counting any saving twice. -/
theorem replacedProduct [DecidableEq J] (Q : Matrix I J Ω) (g : I ↪ J)
    (x : J → ℂ) (u : J → ℝ) (t : ℝ) (w : I → ℝ)
    (hrep : ∀ i, ‖∑ j, (Q i j : ℂ) * x j‖ ≤ exp (t - w i) * u (g i))
    (hother : ∀ j, ‖x j‖ ≤ exp t * u j) :
    (∏ j, ‖((replaceRows Q g).map Ω.val).mulVec x j‖) ≤
      exp (Fintype.card J * t - ∑ i, w i) * ∏ j, u j := by
  let r (j : J) := ∑ i, if g i = j then w i else 0
  have hr : (∑ j, r j) = ∑ i, w i := by
    unfold r
    rw [Finset.sum_comm]
    simp
  have he : (Fintype.card J : ℝ) * t - ∑ i, w i = ∑ j, (t - r j) := by
    rw [sum_sub_distrib, hr, sum_const, card_univ, nsmul_eq_mul]
  rw [he, exp_sum, ← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro j _
  change ‖∑ i, Ω.val (replaceRows Q g j i) * x i‖ ≤ _
  by_cases h : j ∈ Set.range g
  · obtain ⟨l, rfl⟩ := h
    have h₁ : r (g l) = w l := by simp [r, g.injective.eq_iff]
    rw [h₁, replaceRows_apply]
    exact hrep l
  · have h₀ : r j = 0 := sum_eq_zero fun i _ => ite_eq_right (fun e => h ⟨i, e⟩)
    rw [h₀, sub_zero, replaceRows_other Q g h]
    simpa [Matrix.one_apply] using hother j

/-- Archimedean rate for one place after a given extraction. -/
def ArchAt (v : InfinitePlace K) (A : Matrix J J Ω) (x u : ℕ → J → K) (N : ℕ → ℝ)
    (b : ℝ) (φ : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    archProduct v.embedding (A.map Ω.val) (x (φ n)) ≤
      exp ((b + ε) * N (φ n)) * ∏ j, v.val (u (φ n) j)

theorem ArchAt.comp {v : InfinitePlace K} {A : Matrix J J Ω} {x u : ℕ → J → K}
    {N : ℕ → ℝ} {b : ℝ} {φ ψ : ℕ → ℕ} (h : ArchAt v A x u N b φ)
    (hψ : StrictMono ψ) : ArchAt v A x u N b (φ ∘ ψ) :=
  fun ε he => hψ.tendsto_atTop.eventually (h ε he)

/-- Constant factors in the selected rows do not alter an exponential rate. -/
theorem absorbFactor {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {ε : ℝ} (he : 0 < ε) (C : ℝ) :
    ∀ᶠ n in atTop, C ≤ exp (ε * N n) :=
  (Real.tendsto_exp_atTop.comp (hN.const_mul_atTop he)).eventually (eventually_ge_atTop C)

/-- Distribute an arbitrary positive slack over all columns. -/
theorem replacedArchAt [DecidableEq J] (v : InfinitePlace K) (Q : Matrix I J Ω)
    (g : I ↪ J) (u x : ℕ → J → K) {N : ℕ → ℝ} {φ : ℕ → ℕ}
    (hN : Tendsto (N ∘ φ) atTop atTop) (a : ℝ) (w : I → ℝ)
    (hr : ∀ i, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ‖∑ j, (Q i j : ℂ) * v.embedding (x (φ n) j)‖ ≤
        exp ((a - w i + δ) * N (φ n)) * v.val (u (φ n) (g i)))
    (ho : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ j,
      v.val (x (φ n) j) ≤ exp ((a + δ) * N (φ n)) * v.val (u (φ n) j)) :
    ArchAt v (replaceRows Q g) x u N (Fintype.card J * a - ∑ i, w i) φ := by
  intro ε he
  let δ := ε / (Fintype.card J + 1)
  have hd : 0 < δ := div_pos he (by positivity)
  filter_upwards [eventually_all.mpr (fun i => hr i δ hd), ho δ hd,
    hN.eventually (eventually_ge_atTop 0)] with n hr' ho' hn
  have h := replacedProduct Q g (fun j => v.embedding (x (φ n) j))
    (fun j => v.val (u (φ n) j)) ((a + δ) * N (φ n)) (fun i => w i * N (φ n))
    (by intro i; rw [show (a + δ) * N (φ n) - w i * N (φ n) =
      (a - w i + δ) * N (φ n) by ring]; exact hr' i)
    (fun j => (v.norm_embedding_eq _).le.trans (ho' j))
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => v.val.nonneg _)
  rw [exp_le_exp, ← sum_mul, ← mul_assoc, ← sub_mul]
  apply mul_le_mul_of_nonneg_right _ hn
  have hδ : δ * (Fintype.card J + 1) = ε := div_mul_cancel₀ _ (by positivity)
  linarith

end OrbitProof
