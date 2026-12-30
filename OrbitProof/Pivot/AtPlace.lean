module

public import OrbitProof.Pivot.BlockExpansion
public import OrbitProof.Estimates.Expansion
public import OrbitProof.Filtration.Plane
public import OrbitProof.Algebra.Sharp

/-!
# Applying the pivot lemma to the stabilized monomial spaces

The coordinate and monomial labels of the input columns are fixed over the
number field, before choosing an embedding or passing to further subsequences.
-/

@[expose] public noncomputable section

namespace OrbitProof

open Matrix Filter Module Submodule TensorProduct Topology Asymptotics MvPolynomial
open scoped Classical

variable {K M I J D L R A T Y Z : Type} [Field K] [Field M] [Algebra K M]
  [Fintype I] [Fintype J] [Fintype D] [Fintype L] [Fintype R]
  [Fintype T] [Fintype A] [Fintype Y] [Fintype Z]
  [DecidableEq I] [DecidableEq R] [DecidableEq J]
  {Ω : IntermediateField k ℂ}

omit [Fintype J] [DecidableEq J] in
/-- Turn a spanning independent set of labelled products into a basis
with the very same labels. -/
theorem labelledBasis {V : Submodule K M} {X : J → M}
    (hi : LinearIndependent K X) (hs : span K (Set.range X) = V) :
    ∃ B : Basis J K V, ∀ j, (B j : M) = X j := by
  subst V
  exact ⟨Basis.span hi, Basis.coe_span_apply hi⟩

variable [NumberField K]
  {τ : M →ₐ[K] SeqGerm K} {W : Matrix R D M} {w : ℕ → Matrix R D K}
  {a : D → M} {u : ℕ → D → K}
  {y : Y → M} {z : Z → M} {y' : ℕ → Y → K} {z' : ℕ → Z → K}
  {l p d t : ℕ}

omit [DecidableEq J] in
set_option maxHeartbeats 600000 in
theorem MovingChart.monomialExpansion (m : MovingChart τ W w a u I)
    (hy : ∀ i, τ (y i) = germMap K (fun n => y' n i))
    (hz : ∀ i, τ (z i) = germMap K (fun n => z' n i))
    (hu : ∀ j, τ (a j) = germMap K (fun n => u n j))
    (hi : MonomialBasis K y z l p L)
    (hW : W *ᵥ a = 0)
    (hspan : span M (Set.range W.row) = relationSpan a (biSpan K y z l p))
    (r : J → D) (s : J → L)
    (hind : LinearIndependent K (fun j => biMon y z (hi.index (s j)) * a (r j)))
    (hgen : span K (Set.range (fun j => biMon y z (hi.index (s j)) * a (r j))) =
      blockSpace a (biSpan K y z l p))
    (σ : K →+* ℂ) :
    let v := fun j n => σ (biMon (y' n) (z' n) (hi.index j))
    let C := fun n => (kernelChart (w n) m.e).map σ
    ∃ q : D → L → J → k, ∀ᶠ n in atTop, ∀ b i,
      (∑ j, q b i j • (v (s j) n * σ (u n (r j))) = v i n * σ (u n b)) ∧
      ∀ t, ∑ j, q b i j • (v (s j) n * C n (r j) t) = v i n * C n b t := by
  obtain ⟨B, hB⟩ := labelledBasis hind hgen
  let v : L → biSpan K y z l p := fun i => ⟨biMon y z (hi.index i),
    by rw [← hi.spans]; exact subset_span (Set.mem_range_self i)⟩
  have hc (i : I) : (kernelChart W m.e).col i ∈ commonKernel (relationSpan a (biSpan K y z l p)) := by
    rw [← hspan, commonKernel_matrix]
    exact kernelChart_eq W _ m.pivot i
  have hq := blockExpansion_atPlace τ (intoAlgebraic σ) hc (kernelChart_reconstruct W m.e m.pivot hW)
    B r (v ∘ s) hB v (fun j => germ_biMon τ hy hz (hi.index (s j)))
    (fun j => germ_biMon τ hy hz (hi.index j)) hu m.represents
  have he : (algebraMap k ℂ).comp (intoAlgebraic σ) = σ := RingHom.ext fun _ => rfl
  dsimp only at hq
  rw [he] at hq
  exact hq


omit [DecidableEq I] [NumberField K] in
private theorem monomialProducts
    (hy : ∀ i, τ (y i) = germMap K (fun n => y' n i))
    (hz : ∀ i, τ (z i) = germMap K (fun n => z' n i))
    (lo : MonomialBasis K y z l p T) (hi : MonomialBasis K y z (l+d) (p+t) L)
    (pol : I → D → A → MvPolynomial (Y ⊕ Z) K)
    (hp : ∀ i j a, BiBound d t (pol i j a)) :
    ∃ q : T → I × D × A → L → K, ∀ᶠ n in atTop, ∀ i j a r,
      ∑ b, q r (i,j,a) b * biMon (y' n) (z' n) (hi.index b) =
        biMon (y' n) (z' n) (lo.index r) * eval (Sum.elim (y' n) (z' n)) (pol i j a) := by
  let g := fun (v : I × D × A) => pol v.1 v.2.1 v.2.2
  obtain ⟨q, hq⟩ := productExpansion τ
    (fun b => germ_biMon τ hy hz (hi.index b)) (fun r => germ_biMon τ hy hz (lo.index r))
    (fun a => germ_aeval_sum τ hy hz (g a)) (by
      intro r a
      rw [hi.spans]
      have h := mem_exponentBox.mp (lo.mem r)
      exact biSpan_mul K (biMon_mem K _ _ h.1 h.2) (aeval_mem_biSpan _ _ (hp _ _ _)))
  exact ⟨q, hq.mono fun _ hn i j a r => hn r (i,j,a)⟩

set_option maxHeartbeats 1000000 in
/-- At one embedding, apply both coefficient expansions and choose the
replacement rows. Only the final extraction and the replacing system depend
on the embedding. -/
theorem MovingChart.monomialPivot (m : MovingChart τ W w a u I)
    (hy : ∀ i, τ (y i) = germMap K (fun n => y' n i))
    (hz : ∀ i, τ (z i) = germMap K (fun n => z' n i))
    (hu : ∀ j, τ (a j) = germMap K (fun n => u n j))
    (lo : MonomialBasis K y z l p T) (hi : MonomialBasis K y z (l+d) (p+t) L)
    (hW : W *ᵥ a = 0)
    (hspan : span M (Set.range W.row) = relationSpan a (biSpan K y z (l+d) (p+t)))
    (r : J → D) (s : J → L)
    (hind : LinearIndependent K (fun j => biMon y z (hi.index (s j)) * a (r j)))
    (hgen : span K (Set.range (fun j => biMon y z (hi.index (s j)) * a (r j))) =
      blockSpace a (biSpan K y z (l+d) (p+t)))
    (σ : K →+* ℂ) (c : I → D → A → Ω) (f : I → D → A → ℕ → ℂ)
    (pol : I → D → A → MvPolynomial (Y ⊕ Z) K)
    (hp : ∀ i j a, BiBound d t (pol i j a))
    (he : ∀ᶠ n in atTop, ∀ i j a,
      σ (MvPolynomial.eval (Sum.elim (y' (m.φ n)) (z' (m.φ n))) (pol i j a)) = f i j a n)
    {b : ℕ → ℂ} {P₀ : Matrix I D (Ω ⊗[k] ℂ)}
    (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hP : ∀ i j, TensorTendsto
      (fun n => normalizeRight (formalRows (k := k) c f n) (b n) i j) (P₀ i j))
    (hdet : (P₀ * rightMatrix k Ω (m.L.map Complex.ofReal)).det ≠ 0)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    let V := fun n j => biMon (y' (m.φ n)) (z' (m.φ n)) (hi.index (s j))
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (B : Type) (_ : Fintype B),
      Fintype.card B = Fintype.card T ∧
      ∃ (v : B → ℕ → ℂ) (Q : Matrix (I × B) J Ω) (g : (I × B) ↪ J),
        (replaceRows Q g).det ≠ 0 ∧
        (∀ i a, (fun n => b (φ (ψ n)) * v a n) =O[atTop] fun n => σ (V (φ (ψ n)) (g (i,a)))) ∧
        ∀ᶠ n in atTop, ∀ i a,
          ∑ j, (Q (i,a) j : ℂ) * σ (u (m.φ (φ (ψ n))) (r j) * V (φ (ψ n)) j) =
            v a n * ∑ j, (∑ α, (c i j α : ℂ) * f i j α (φ (ψ n))) *
              σ (u (m.φ (φ (ψ n))) j) := by
  have : IsDomain (Ω ⊗[k] ℂ) := tensorDomain k Ω ℂ
  obtain ⟨q, hq⟩ := m.monomialExpansion hy hz hu hi hW hspan r s hind hgen σ
  obtain ⟨p', hp'⟩ := monomialProducts hy hz lo hi pol hp
  let low := fun j n => biMon (y' n) (z' n) (lo.index j)
  let high := fun j n => biMon (y' n) (z' n) (hi.index j)
  obtain ⟨ψ, hψ, U, ⟨S⟩⟩ := scales
    (fun n => evalCombination σ low (m.φ (φ n)))
    (fun g hg => (m.mono.comp hφ).tendsto_atTop.eventually
      (evalCombination_ne τ (fun r => germ_biMon τ hy hz (lo.index r)) lo.indep σ g hg))
  let B := Fin (finrank k (T → k))
  let ρ := φ ∘ ψ
  let μ := m.φ ∘ ρ
  have hρ := (hφ.comp hψ).tendsto_atTop
  have hμ := (m.mono.comp (hφ.comp hψ)).tendsto_atTop
  let z₁ (a : B) (n : ℕ) := evalCombination σ low (μ n) (U a)
  let z₂ := fun j n => σ (high j (μ n))
  let y₁ := fun i a j α b => ∑ r, U a r * intoAlgebraic σ (p' r (i,j,α) b)
  have h₁ : ∀ᶠ n in atTop, ∀ i a j α, ∑ b, y₁ i a j α b • z₂ b n =
      z₁ a n * f i j α (ρ n) := by
    filter_upwards [hμ.eventually hp', hρ.eventually he] with n hn he'
    intro i a j α
    apply evalCombination_expand σ (fun r => p' r (i,j,α))
      (fun b => high b (μ n)) (fun r => low r (μ n)) (f i j α (ρ n)) (U a)
    intro r
    rw [← he' i j α]
    exact (by simpa only [map_sum, map_mul, high, low, μ, ρ, Function.comp_apply] using congrArg σ (hn i j α r))
  let C := fun n => (kernelChart (w (μ n)) m.e).map σ
  obtain ⟨χ, hχ, Q, g, -, hd, ho, hval⟩ :=
    pivotOnBlocks Ω.val c (fun i j α => f i j α ∘ ρ) r (fun j => z₂ (s j)) z₂
      S (fun j n => σ (u (μ n) j)) C y₁ q h₁ (hμ.eventually hq)
      (b := b ∘ ρ) (hρ.eventually hb) (C₀ := m.L.map Complex.ofReal)
      (fun j i => (m.limit_at σ j i).comp hρ)
      (fun i j => (hP i j).comp hρ) hdet
  refine ⟨ψ ∘ χ, hψ.comp hχ, B, inferInstance, ?_,
    fun a n => z₁ a (χ n), Q, g, hd, ho, ?_⟩
  · simp [B]
  · filter_upwards [hχ.tendsto_atTop.eventually hval] with n hn
    intro i a
    refine Eq.trans ?_ (hn i a)
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, mul_comm (σ (u _ _))]
    rfl

end OrbitProof
