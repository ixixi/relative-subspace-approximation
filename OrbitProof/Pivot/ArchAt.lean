module

public import OrbitProof.Pivot.AtPlace
public import OrbitProof.Estimates.Rate
public import OrbitProof.Estimates.Arch

/-!
# Archimedean savings on the moving plane

The block labels, the integer vector and the monomials are common to all
places. The replacing system is allowed to depend on the place.
-/

@[expose] public noncomputable section

namespace OrbitProof

open Matrix Filter Module Submodule TensorProduct Topology Asymptotics NumberField Real MvPolynomial
open scoped Classical

variable {K M I J D L R A T Y Z : Type} [Field K] [Field M] [Algebra K M]
  [Fintype I] [Fintype J] [Fintype D] [Fintype L] [Fintype R]
  [Fintype T] [Fintype A] [Fintype Y] [Fintype Z]
  [DecidableEq I] [DecidableEq R] [DecidableEq J]
  {Ω : IntermediateField k ℂ} [NumberField K]
  {τ : M →ₐ[K] SeqGerm K} {W : Matrix R D M} {w : ℕ → Matrix R D K}
  {a : D → M} {x : ℕ → D → ℤ}
  {y : Y → M} {z : Z → M} {y' : ℕ → Y → K} {z' : ℕ → Z → K}
  {l p d t : ℕ}

set_option maxHeartbeats 1000000 in
/-- A fixed labelled block basis at one place gives the full weight once
for each monomial in the smaller space. -/
theorem MovingChart.monomialArch (m : MovingChart τ W w a (fun n j => (x n j : K)) I)
    (hy : ∀ i, τ (y i) = germMap K (fun n => y' n i))
    (hz : ∀ i, τ (z i) = germMap K (fun n => z' n i))
    (hu : ∀ j, τ (a j) = germMap K (fun n => (x n j : K)))
    (lo : MonomialBasis K y z l p T) (hi : MonomialBasis K y z (l+d) (p+t) L)
    (hW : W *ᵥ a = 0)
    (hspan : span M (Set.range W.row) = relationSpan a (biSpan K y z (l+d) (p+t)))
    (r : J → D) (s : J → L)
    (hind : LinearIndependent K (fun j => biMon y z (hi.index (s j)) * a (r j)))
    (hgen : span K (Set.range (fun j => biMon y z (hi.index (s j)) * a (r j))) =
      blockSpace a (biSpan K y z (l+d) (p+t)))
    (v : InfinitePlace K) (c : I → D → A → Ω) (f : I → D → A → ℕ → ℂ)
    (pol : I → D → A → MvPolynomial (Y ⊕ Z) K)
    (hp : ∀ i j a, BiBound d t (pol i j a))
    (he : ∀ᶠ n in atTop, ∀ i j a,
      v.embedding (MvPolynomial.eval (Sum.elim (y' (m.φ n)) (z' (m.φ n))) (pol i j a)) = f i j a n)
    {b : ℕ → ℂ} {P₀ : Matrix I D (Ω ⊗[k] ℂ)}
    (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hP : ∀ i j, TensorTendsto
      (fun n => normalizeRight (formalRows (k := k) c f n) (b n) i j) (P₀ i j))
    (hdet : (P₀ * rightMatrix k Ω (m.L.map Complex.ofReal)).det ≠ 0)
    (weight : I → ℝ)
    (hN : Tendsto (fun n => (scaleNat (x (m.φ n)) : ℝ)) atTop atTop)
    (hr : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ‖∑ j, (∑ α, (c i j α : ℂ) * f i j α n) * (x (m.φ n) j : ℂ)‖ ≤
        ‖b n‖ * exp ((1 - weight i + ε) * scaleNat (x (m.φ n))))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    let V := fun n j => biMon (y' (m.φ n)) (z' (m.φ n)) (hi.index (s j))
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ U : Matrix J J Ω, U.det ≠ 0 ∧
      ArchAt v U (fun n j => (x (m.φ n) (r j) : K) * V n j) V
        (fun n => scaleNat (x (m.φ n)))
        ((Fintype.card J : ℝ) - Fintype.card T * ∑ i, weight i) (φ ∘ ψ) := by
  let V := fun n j => biMon (y' (m.φ n)) (z' (m.φ n)) (hi.index (s j))
  let N := fun n => (scaleNat (x (m.φ n)) : ℝ)
  let X := fun n j => (x (m.φ n) (r j) : K) * V n j
  obtain ⟨ψ, hψ, B, _, hB, z₁, Q, g, hd, ho, hval⟩ :=
    m.monomialPivot hy hz hu lo hi hW hspan r s hind hgen v.embedding c f pol hp he hb hP hdet hφ
  let μ := φ ∘ ψ
  have hμ : Tendsto μ atTop atTop := (hφ.comp hψ).tendsto_atTop
  have ht : Tendsto (N ∘ μ) atTop atTop := hN.comp hμ
  refine ⟨ψ, hψ, replaceRows Q g, hd, ?_⟩
  have hsum : (Fintype.card J : ℝ) - Fintype.card T * ∑ i, weight i =
      (Fintype.card J : ℝ) * 1 - ∑ t : I × B, weight t.1 := by
    simp [Fintype.sum_prod_type, hB, Finset.mul_sum]
  rw [hsum]
  apply replacedArchAt v Q g V X (φ := μ) ht 1 (fun t => weight t.1)
  · rintro ⟨i, a⟩ δ hδ
    obtain ⟨C, hC⟩ := (ho i a).bound
    have hδ' : 0 < δ / 2 := by positivity
    filter_upwards [hC, hval, hμ.eventually (hr i _ hδ'), absorbFactor ht hδ' C] with n hn hv hs hc
    have heq : ∑ j, (Q (i,a) j : ℂ) * v.embedding (X (μ n) j) =
        z₁ a n * ∑ j, (∑ α, (c i j α : ℂ) * f i j α (μ n)) * (x (m.φ (μ n)) j : ℂ) := by
      simpa only [X, V, μ, Function.comp_apply, map_intCast] using hv i a
    have hb' : ‖b (μ n) * z₁ a n‖ ≤
        exp (δ / 2 * N (μ n)) * v.val (V (μ n) (g (i,a))) := by
      rw [← show ‖v.embedding (V (μ n) (g (i,a)))‖ = v.val (V (μ n) (g (i,a))) from
        v.norm_embedding_eq _]
      exact hn.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    rw [heq, norm_mul]
    calc
      _ ≤ ‖z₁ a n‖ * (‖b (μ n)‖ * exp ((1 - weight i + δ / 2) * N (μ n))) :=
        mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      _ = ‖b (μ n) * z₁ a n‖ * exp ((1 - weight i + δ / 2) * N (μ n)) := by rw [norm_mul]; ring
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_right hb' (exp_pos _).le).trans_eq
        rw [mul_right_comm, ← exp_add, show δ / 2 * N (μ n) + (1 - weight i + δ / 2) * N (μ n) =
          (1 - weight i + δ) * N (μ n) by ring]
  · intro δ hδ
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with n hn
    intro j
    have hval' : v.val (X (μ n) j) = ‖(x (m.φ (μ n)) (r j) : ℂ)‖ * v.val (V (μ n) j) := by
      rw [show X (μ n) j = (x (m.φ (μ n)) (r j) : K) * V (μ n) j from rfl, map_mul]
      congr 1
      exact (v.norm_embedding_eq _).symm.trans (by rw [map_intCast])
    rw [hval']
    apply mul_le_mul_of_nonneg_right _ (v.val.nonneg _)
    refine (norm_complex_int_le _ _).trans ((height_exp_scale _).trans ?_)
    rw [exp_le_exp]
    exact le_mul_of_one_le_left hn (by linarith)

end OrbitProof
