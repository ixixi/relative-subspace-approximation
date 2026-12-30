module

public import OrbitProof.Filtration.Evaluation
public import OrbitProof.Pivot.Scale
public import OrbitProof.Orbit.Basic

/-! # Monomial bases and expansion before extending the coefficients -/

@[expose] public noncomputable section
namespace OrbitProof

open NumberField Filter Finset Module Submodule
open scoped Classical

variable {M K : Type} [Field K] [Field M] [Algebra K M]
variable {Y Z I J A : Type} [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]

/-- A monomial basis records its exponents as well as its independent
values in the field of stabilized germs. -/
structure MonomialBasis (K : Type) [Field K] [Algebra K M]
    (y : Y → M) (z : Z → M) (L P : ℕ) (I : Type) where
  index : I → (Y → ℕ) × (Z → ℕ)
  mem : ∀ i, index i ∈ exponentBox Y Z L P
  indep : LinearIndependent K (fun i => biMon y z (index i))
  spans : span K (Set.range fun i => biMon y z (index i)) = biSpan K y z L P

variable {L P : ℕ} {y : Y → M} {z : Z → M}

theorem MonomialBasis.card (b : MonomialBasis K y z L P I) :
    Fintype.card I = finrank K (biSpan K y z L P) := by
  rw [← b.spans, finrank_span_eq_card b.indep]

theorem monomialBasis (K : Type) [Field K] [Algebra K M]
    (y : Y → M) (z : Z → M) (L P : ℕ) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (MonomialBasis K y z L P I) := by
  let : LinearOrder ((Y → ℕ) × (Z → ℕ)) := IsWellOrder.linearOrder WellOrderingRel
  let s := Filtration.kept K (biMon y z) (exponentBox Y Z L P)
  obtain ⟨hind, hs⟩ := Filtration.kept_basis K (biMon y z) (exponentBox Y Z L P)
  refine ⟨s, inferInstance, ⟨⟨Subtype.val, fun i =>
    ((Filtration.mem_kept K _).mp i.prop).1, hind.linearIndependent, ?_⟩⟩⟩
  rw [Set.image_eq_range] at hs
  exact hs

/-- The expansion in the larger monomial space is performed over the
original number field. Only finitely many equalities have to hold at once. -/
theorem productExpansion [Fintype A] (τ : M →ₐ[K] SeqGerm K)
    {u : J → M} {w : I → M} {f : A → M}
    {u' : J → ℕ → K} {w' : I → ℕ → K} {f' : A → ℕ → K}
    (hu : ∀ j, τ (u j) = germMap K (u' j))
    (hw : ∀ i, τ (w i) = germMap K (w' i))
    (hf : ∀ a, τ (f a) = germMap K (f' a))
    (hs : ∀ i a, w i * f a ∈ span K (Set.range u)) :
    ∃ p : I → A → J → K, ∀ᶠ n in atTop, ∀ i a,
      ∑ j, p i a j * u' j n = w' i n * f' a n := by
  choose p hp using fun i a => (mem_span_range_iff_exists_fun K).mp (hs i a)
  refine ⟨p, eventually_all.mpr fun i => eventually_all.mpr fun a => ?_⟩
  have h : germMap K (∑ j, p i a j • u' j) = germMap K (w' i * f' a) := by
    simpa only [map_sum, map_smul, map_mul, hu, hw, hf] using congrArg τ (hp i a)
  filter_upwards [germMap_eq.mp h] with n hn
  simpa [Finset.sum_apply] using hn

variable [NumberField K]

/-- Every archimedean embedding of the number field takes values in the
fixed copy of the algebraic numbers. -/
def intoAlgebraic (σ : K →+* ℂ) : K →+* k :=
  σ.codRestrict k fun x => mem_algebraicClosure_iff.mpr
    (((Algebra.IsIntegral.isIntegral x).map σ.toRatAlgHom).isAlgebraic)

theorem intoAlgebraic_apply (σ : K →+* ℂ) (x : K) :
    (intoAlgebraic σ x : ℂ) = σ x := rfl

/-- Evaluation of a constant vector of algebraic coefficients. -/
def evalCombination (σ : K →+* ℂ) (w : I → ℕ → K) (n : ℕ) : (I → k) →ₗ[k] ℂ where
  toFun c := ∑ i, c i • σ (w i n)
  map_add' c d := by simp [add_smul, sum_add_distrib]
  map_smul' a c := by simp [mul_smul, Finset.smul_sum]

theorem evalCombination_ne (τ : M →ₐ[K] SeqGerm K)
    {w : I → M} {w' : I → ℕ → K} (hw : ∀ i, τ (w i) = germMap K (w' i))
    (hi : LinearIndependent K w) (σ : K →+* ℂ) (c : I → k) (hc : c ≠ 0) :
    ∀ᶠ n in atTop, evalCombination σ w' n c ≠ 0 := by
  filter_upwards [eventual_embedded_ne τ hw hi (intoAlgebraic σ) hc] with n hn he
  apply hn
  apply k.val.injective
  rw [map_zero, map_sum]
  simp only [map_mul]
  change (∑ i, (c i : ℂ) * σ (w' i n)) = 0
  exact he

theorem evalCombination_expand (σ : K →+* ℂ)
    (p : I → J → K) (u : J → K) (w : I → K) (t : ℂ) (c : I → k)
    (hp : ∀ i, ∑ j, σ (p i j) * σ (u j) = σ (w i) * t) :
    ∑ j, (∑ i, c i * intoAlgebraic σ (p i j)) • σ (u j) =
      (∑ i, c i • σ (w i)) * t := by
  simp only [Algebra.smul_def, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (∑ j, (c i : ℂ) * σ (p i j) * σ (u j)) = (c i : ℂ) * σ (w i) * t
  simpa only [← mul_assoc, Finset.mul_sum]
    using congrArg ((c i : ℂ) * ·) (hp i)

/-- Reparametrize the smaller space after splitting it into scales.
The coefficients in this second expansion are algebraic numbers. -/
theorem scaledExpansion [Fintype A] (τ : M →ₐ[K] SeqGerm K)
    {w : I → M} {w' : I → ℕ → K} (hw : ∀ i, τ (w i) = germMap K (w' i))
    (hi : LinearIndependent K w) (σ : K →+* ℂ)
    {p : I → A → J → K} {u : J → ℕ → K} {f : A → ℕ → ℂ}
    (hp : ∀ᶠ n in atTop, ∀ i a,
      ∑ j, σ (p i a j) * σ (u j n) = σ (w' i n) * f a n)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (W : Type) (_ : Fintype W),
      Fintype.card W = Fintype.card I ∧ ∃ (v : W → ℕ → ℂ) (_ : Scales k v)
      (q : W → A → J → k), ∀ᶠ n in atTop, ∀ l a,
        ∑ j, q l a j • σ (u j (φ (ψ n))) = v l n * f a (φ (ψ n)) := by
  obtain ⟨ψ, hψ, B, ⟨hB⟩⟩ := scales (fun n => evalCombination σ w' (φ n))
    (fun c hc => hφ.tendsto_atTop.eventually (evalCombination_ne τ hw hi σ c hc))
  refine ⟨ψ, hψ, Fin (finrank k (I → k)), inferInstance, ?_, _, hB,
    fun l a j => ∑ i, B l i * intoAlgebraic σ (p i a j), ?_⟩
  · simp
  · filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually hp] with n hn
    intro l a
    exact evalCombination_expand σ (fun i => p i a) (fun j => u j (φ (ψ n)))
      (fun i => w' i (φ (ψ n))) (f a (φ (ψ n))) (B l) (fun i => hn i a)

end OrbitProof
