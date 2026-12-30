module

public import OrbitProof.Estimates.Product

/-! # The contradiction with independence on every tail -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Real Finset
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {K J : Type} [Field K] [Fintype J]

def IndependentTail (x : ℕ → J → K) : Prop :=
  ∀ c : J → K, c ≠ 0 → ∀ᶠ n in atTop, ∑ j, c j * x n j ≠ 0

theorem IndependentTail.comp {x : ℕ → J → K} (hx : IndependentTail x)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : IndependentTail (x ∘ φ) :=
  fun c hc => hφ.eventually (hx c hc)

theorem IndependentTail.nonzero [Nonempty J] {x : ℕ → J → K} (hx : IndependentTail x) :
    ∀ᶠ n in atTop, x n ≠ 0 := by
  filter_upwards [hx 1 one_ne_zero] with n hn e
  exact hn (by simp [e])

theorem IndependentTail.linear {x : ℕ → J → K} (hx : IndependentTail x)
    {f : (J → K) →ₗ[K] K} (hf : f ≠ 0) : ∀ᶠ n in atTop, f (x n) ≠ 0 := by
  let c := fun j => f (Pi.single j 1)
  have he (u : J → K) : f u = ∑ j, c j * u j := by
    have h : (∑ j, u j • (Pi.single j 1 : J → K)) = u := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [← h]
    simp only [map_sum, map_smul, smul_eq_mul, c, mul_comm]
  have hc : c ≠ 0 := by
    intro h
    apply hf
    apply LinearMap.ext
    intro u
    rw [he, h]
    simp
  exact (hx c hc).mono fun n hn => (he _).symm ▸ hn

variable [NumberField K] {Ω : IntermediateField k ℂ}

/-- The archimedean bound and the finite bound are independent estimates.
The dimensions enter only through the number of columns in the cost term. -/
theorem gain_nonneg [Nonempty J] (hΩ : ST Ω) (S : Marks K)
    (A : InfinitePlace K → Matrix J J ℂ)
    (ha : ∀ v, LinearIndependent ℂ (A v).row) (hA : ∀ v i j, A v i j ∈ Ω)
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {a u : ℕ → J → K} (hind : IndependentTail (fun n => a n * u n))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hu : ∀ᶠ n in atTop, ∀ j, height (u n j) ≤ C * N n)
    (hB' : ∀ᶠ n in atTop, ∀ j, height (a n j) ≤ B * N n)
    (haway : ∀ᶠ n in atTop, ∀ j, Away S (a n j))
    {D : ℕ → ℕ} (hD : ∀ n, 0 < D n)
    {b e g : ℝ}
    (harch : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ v : InfinitePlace K,
      archProduct v.embedding (A v) (a n * u n) ≤ exp ((b + ε) * N n) * ∏ j, v.val (u n j))
    (hfin : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, finiteProduct S (a n) ≤ exp ((e + ε) * N n))
    (hcost : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ j,
      Away S ((D n : K) * u n j) ∧
      marked S ((D n : K) * u n j) ≤ exp ((g + ε) * N n)) :
    0 ≤ b + e + Fintype.card J * g := by
  by_contra! h
  let κ := -(b + e + Fintype.card J * g) / 2
  have hk : 0 < κ := by unfold κ; linarith
  let ε := κ / (Fintype.card J + 2)
  have he : 0 < ε := by unfold ε; positivity
  let x := fun n => (D n : K) • (a n * u n)
  have hx : ∀ᶠ n in atTop, x n ≠ 0 := by
    filter_upwards [hind.nonzero] with n hn
    exact smul_ne_zero (Nat.cast_ne_zero.mpr (hD n).ne') hn
  have hi : ∀ᶠ n in atTop, IntegralOutside S (x n) := by
    filter_upwards [haway, hcost ε he] with n hn hd
    intro v hv j
    change v.abv ((D n : K) * (a n j * u n j)) ≤ 1
    rw [mul_left_comm]
    exact ((hn j).mul (hd j).1) v hv
  have hr : ∀ᶠ n in atTop, rawProduct (localValues S InfinitePlace.embedding A) (x n)
      ≤ exp (-κ * N n) := by
    filter_upwards [harch ε he, hfin ε he, hcost ε he] with n har hf hcost'
    apply (rawProduct_bound S InfinitePlace.embedding InfinitePlace.norm_embedding_eq A
      (a n) (u n) (D n : K) har hf (fun j => (hcost' j).2)).trans_eq
    have ht : ε * (Fintype.card J + 2) = κ := div_mul_cancel₀ _ (by positivity)
    congr 1
    have heq : κ = -(b + e + Fintype.card J * g) / 2 := rfl
    linear_combination (N n) * ht + 2 * (N n) * heq
  have hh := projHt_columns hD hu hB'
  obtain ⟨f, hf, hfreq⟩ := rawCover hΩ S InfinitePlace.embedding
    InfinitePlace.norm_embedding_eq A ha hA hN x (by positivity) hk hx hi hh hr
  obtain ⟨n, hn, hn'⟩ := (hfreq.and_eventually (hind.linear hf)).exists
  rw [show x n = (D n : K) • (a n * u n) from rfl, map_smul, smul_eq_mul] at hn
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (hD n).ne') hn' hn

end OrbitProof
