module

public import OrbitProof.Estimates.Arch
public import OrbitProof.Estimates.Expansion
public import OrbitProof.Pivot.Tensor
public import OrbitProof.Algebra.Domain

/-! # Scalar cancellation at one place -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Real Finset Asymptotics TensorProduct
open scoped Classical

variable {K M I J A : Type} [Field K] [NumberField K] [Field M] [Algebra K M]
    [Fintype I] [Fintype J] [Fintype A] {Ω : IntermediateField k ℂ}

/-- The scalar pivot saves the full prescribed exponent once for every
basis vector of the smaller space. -/
theorem scalarArch [DecidableEq J] (v : InfinitePlace K)
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (τ : M →ₐ[K] SeqGerm K) {w : I → M} {w' : I → ℕ → K}
    (hw : ∀ i, τ (w i) = germMap K (w' i)) (hi : LinearIndependent K w)
    (c : A → Ω) (u : ℕ → J → K) (f : A → ℕ → ℂ)
    {p : I → A → J → K}
    (hp : ∀ᶠ n in atTop, ∀ i a,
      ∑ j, v.embedding (p i a j) * v.embedding (u n j) = v.embedding (w' i n) * f a n)
    {b : ℕ → ℂ} (hb : ∀ᶠ n in atTop, b n ≠ 0)
    {P : Ω ⊗[k] ℂ} (hP : P ≠ 0)
    (hlim : TensorTendsto (fun n => ∑ a, c a ⊗ₜ[k] (f a n / b n)) P)
    {θ : ℝ} (hsmall : ∀ᶠ n in atTop, ‖∑ a, (c a : ℂ) * f a n‖ ≤ ‖b n‖ * exp (-θ * N n))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ Mv : Matrix J J Ω, Mv.det ≠ 0 ∧
      ArchAt v Mv u u N (-(Fintype.card I : ℝ) * θ) (φ ∘ ψ) := by
  have : IsDomain (Ω ⊗[k] ℂ) := tensorDomain k Ω ℂ
  obtain ⟨ψ, hψ, W, _, hW, z, hz, q, hq⟩ :=
    scaledExpansion τ hw hi v.embedding (u := fun j n => u n j) (f := f) hp hφ
  let ρ := φ ∘ ψ
  have hρ := (hφ.comp hψ).tendsto_atTop
  obtain ⟨χ, hχ, Q, g, _, hdet, ho, hval⟩ :=
    scalarPivot Ω.val c (fun a => f a ∘ ρ) (fun j n => v.embedding (u (ρ n) j))
      hz q hq (hρ.eventually hb) hP (hlim.comp hρ)
  let μ := ρ ∘ χ
  have hμ : Tendsto μ atTop atTop := hρ.comp hχ.tendsto_atTop
  have ht : Tendsto (N ∘ μ) atTop atTop := hN.comp hμ
  refine ⟨ψ ∘ χ, hψ.comp hχ, replaceRows Q g, hdet, ?_⟩
  have he : -(Fintype.card I : ℝ) * θ =
      Fintype.card J * (0 : ℝ) - ∑ _ : Unit × W, θ := by simp [hW]
  rw [he]
  apply replacedArchAt v Q g u u (φ := μ) ht 0 (fun _ => θ)
  · rintro ⟨_, l⟩ δ hδ
    obtain ⟨C, hC⟩ := (ho l).bound
    filter_upwards [hC, hχ.tendsto_atTop.eventually hval, hμ.eventually hsmall,
      absorbFactor ht hδ C] with n hn hv hs hcn
    have hval' : ∑ j, (Q ((), l) j : ℂ) * v.embedding (u (μ n) j) =
        z l (χ n) * ∑ a, (c a : ℂ) * f a (μ n) := hv l
    have hb' : ‖b (μ n) * z l (χ n)‖ ≤ exp (δ * N (μ n)) * v.val (u (μ n) (g ((),l))) := by
      rw [← show ‖v.embedding (u (μ n) (g ((),l)))‖ = v.val (u (μ n) (g ((),l))) from v.norm_embedding_eq _]
      exact hn.trans (mul_le_mul_of_nonneg_right hcn (norm_nonneg _))
    rw [hval', norm_mul]
    calc
      _ ≤ ‖z l (χ n)‖ * (‖b (μ n)‖ * exp (-θ * N (μ n))) :=
        mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ = ‖b (μ n) * z l (χ n)‖ * exp (-θ * N (μ n)) := by rw [norm_mul]; ring
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_right hb' (exp_pos _).le).trans_eq
        rw [mul_right_comm, ← exp_add, show δ * N (μ n) + -θ * N (μ n) =
          (0 - θ + δ) * N (μ n) by ring]
  · intro δ hδ
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    intro j
    exact le_mul_of_one_le_left (v.val.nonneg _) (one_le_exp_iff.mpr
      (mul_nonneg (by linarith) hn))

end OrbitProof
