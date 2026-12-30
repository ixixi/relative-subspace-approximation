module

public import OrbitProof.Estimates.ScalarArch
public import OrbitProof.Estimates.Stage

/-! # A scalar estimate over a stabilized field of germs -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Real TensorProduct MvPolynomial Module
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.CurvePeriods
open scoped Classical

variable {F : IntermediateField ℚ ℂ} [NumberField F] {Ω : IntermediateField k ℂ}
    {Y Z A : Type} [Fintype Y] [Fintype Z] [Fintype A]
    {M : Type} [Field M] [Algebra F M]

omit [NumberField F] in
/-- Interpret an embedded polynomial before every use of the scalar pivot.
The choice of representatives may depend on the place. -/
theorem polynomialExpansion {D U L P : ℕ}
    {I J : Type} [Fintype I] [Fintype J]
    {y : Y → M} {z : Z → M} {y' : ℕ → Y → F} {z' : ℕ → Z → F}
    (τ : M →ₐ[F] SeqGerm F)
    (hy : ∀ i, τ (y i) = germMap F (fun n => y' n i))
    (hz : ∀ j, τ (z j) = germMap F (fun n => z' n j))
    (lo : MonomialBasis F y z L P I) (hi : MonomialBasis F y z (L+D) (P+U) J)
    (v : InfinitePlace F) {f : A → ℕ → ℂ}
    (p : A → MvPolynomial (Y ⊕ Z) F) (hp : ∀ a, BiBound D U (p a))
    (he : ∀ a n, v.embedding (eval (Sum.elim (y' n) (z' n)) (p a)) = f a n) :
    ∃ q : I → A → J → F, ∀ᶠ n in atTop, ∀ i a,
      ∑ j, v.embedding (q i a j) * v.embedding (biMon (y' n) (z' n) (hi.index j)) =
        v.embedding (biMon (y' n) (z' n) (lo.index i)) * f a n := by
  have hs (i : I) (a : A) : biMon y z (lo.index i) * aeval (Sum.elim y z) (p a) ∈
      Submodule.span F (Set.range fun j => biMon y z (hi.index j)) := by
    rw [hi.spans]
    have h := mem_exponentBox.mp (lo.mem i)
    exact biSpan_mul F (biMon_mem F _ _ h.1 h.2) (aeval_mem_biSpan _ _ (hp a))
  obtain ⟨q, hq⟩ := productExpansion τ
    (fun j => germ_biMon τ hy hz (hi.index j)) (fun i => germ_biMon τ hy hz (lo.index i))
    (fun a => germ_aeval_sum τ hy hz (p a)) hs
  refine ⟨q, ?_⟩
  filter_upwards [hq] with n hn
  intro i a
  simpa only [map_sum, map_mul, he] using congrArg v.embedding (hn i a)

/-- Before substituting the degree growth bounds, the scalar estimate
counts the two monomial spaces separately. -/
theorem scalarStage (hΩ : ST Ω) {m : ℕ} (hm : 0 < m)
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {η : ℝ} (hη : 0 ≤ η)
    {y : Y → M} {z : Z → M} {y' : ℕ → Y → F} {z' : ℕ → Z → F}
    (τ : M →ₐ[F] SeqGerm F)
    (hyg : ∀ i, τ (y i) = germMap F (fun n => y' n i))
    (hzg : ∀ j, τ (z j) = germMap F (fun n => z' n j))
    (hy : ∀ᶠ n in atTop, ∀ i, absLogHeight₁ (y' n i : ℂ) ≤ η * N n)
    (hz : ∀ j, IsAux m N (fun n => (z' n j : ℂ)))
    {D U : ℕ} (L P : ℕ) (c : A → Ω) (f : A → ℕ → ℂ)
    (hp : ∀ v : InfinitePlace F, ∃ p : A → MvPolynomial (Y ⊕ Z) F,
      (∀ a, BiBound D U (p a)) ∧
      ∀ a n, v.embedding (eval (Sum.elim (y' n) (z' n)) (p a)) = f a n)
    {b : ℕ → ℂ} (hb : ∀ᶠ n in atTop, b n ≠ 0)
    {p₀ : Ω ⊗[k] ℂ} (hP : p₀ ≠ 0)
    (hlim : TensorTendsto (fun n => ∑ a, c a ⊗ₜ[k] (f a n / b n)) p₀)
    {θ : ℝ} (hsmall : ∀ᶠ n in atTop, ‖∑ a, (c a : ℂ) * f a n‖ ≤ ‖b n‖ * exp (-θ * N n)) :
    (finrank F (biSpan F y z L P) : ℝ) * θ ≤
      (finrank F (biSpan F y z (L+D) (P+U)) : ℝ) * (blockFactor F Y * (L+D) * η) := by
  obtain ⟨S, _, hs⟩ := marksFor F hm ∅
  obtain ⟨I, _, ⟨lo⟩⟩ := monomialBasis F y z L P
  obtain ⟨J, _, ⟨hi⟩⟩ := monomialBasis F y z (L+D) (P+U)
  have : Nonempty J := Fintype.card_pos_iff.mp
    (hi.card.symm ▸ biSpan_pos F y z (L+D) (P+U))
  let u (n : ℕ) (j : J) := biMon (y' n) (z' n) (hi.index j)
  have hind : IndependentTail u :=
    fun _ hc => eventual_sum_ne τ (fun j => germ_biMon τ hyg hzg (hi.index j)) hi.indep hc
  have harch (v : InfinitePlace F) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ A : Matrix J J Ω, A.det ≠ 0 ∧
        ArchAt v A u u N (-(Fintype.card I : ℝ) * θ) (φ ∘ ψ) := by
    obtain ⟨p, hpd, he⟩ := hp v
    obtain ⟨q, hq⟩ := polynomialExpansion τ hyg hzg lo hi v p hpd he
    exact scalarArch v hN τ (fun i => germ_biMon τ hyg hzg (lo.index i)) lo.indep
      c u f (p := q) hq hb hP hlim hsmall hφ
  have h := stageGain hΩ hs hN hη hy hz hi.index hi.mem (fun _ => 1) u (fun _ _ => rfl)
    (by simpa using hind) (B := 0) le_rfl (by simp)
    (.of_forall fun _ _ => Away.of_integral S isIntegral_one)
    (b := -(Fintype.card I : ℝ) * θ) (e := 0) (by simpa using harch)
    (fun ε he => by
      filter_upwards [hN.eventually (eventually_ge_atTop 0)] with n hn
      simpa [finiteProduct] using mul_nonneg he.le hn)
  rw [lo.card, hi.card] at h
  push_cast at h ⊢
  linarith

end OrbitProof
