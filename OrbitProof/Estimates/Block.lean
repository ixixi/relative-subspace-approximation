module

public import OrbitProof.Estimates.Expansion
public import OrbitProof.Estimates.FiniteRate
public import OrbitProof.Estimates.Stage
public import OrbitProof.Filtration.ColumnBasis

/-! # An integral vector in a common block basis -/

public section
namespace OrbitProof

open NumberField Filter Module Submodule
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

variable {D R L J Y Z K M : Type} [Fintype D] [Fintype R] [Fintype L] [Fintype J]
    [Fintype Y] [Fintype Z] [Field K] [Field M] [Algebra K M]
    {y : Y → M} {z : Z → M} {l p : ℕ} {a : D → M}

theorem int_height_scale (K : Type) [Field K] [NumberField K] (x : D → ℤ) (j : D) :
    height (x j : K) ≤ (scaleNat x : ℝ) := by
  refine affineHeight_le_of_integral (x := fun _ : Unit => (x j : K))
    (Nat.cast_nonneg _) (fun _ => isIntegral_intCast (x j)) ?_
  intro σ _
  rw [map_intCast]
  exact (norm_complex_int_le _ _).trans (height_exp_scale _)

theorem MonomialBasis.block (hi : MonomialBasis K y z l p L) (B : R ↪ D)
    (hinj : Function.Injective (blockSum (a ∘ B) (biSpan K y z l p))) :
    ∃ (J : Type) (_ : Fintype J) (r : J → D) (s : J → L) (ι : R × L ↪ J),
      (∀ v, r (ι v) = B v.1) ∧
      LinearIndependent K (fun j => biMon y z (hi.index (s j)) * a (r j)) ∧
      span K (Set.range (fun j => biMon y z (hi.index (s j)) * a (r j))) =
        blockSpace a (biSpan K y z l p) ∧
      Fintype.card J = finrank K (blockSpace a (biSpan K y z l p)) := by
  obtain ⟨S, hs, hind, hgen, _⟩ := extend_blocks B hinj hi.indep hi.spans
  let ι : R × L ↪ S := ⟨fun v => ⟨(B v.1, v.2), hs _ _⟩,
    fun _ _ e => Prod.ext (B.injective (congrArg (fun j : S => j.val.1) e))
      (congrArg (fun j : S => j.val.2) e)⟩
  rw [Set.image_eq_range] at hgen
  exact ⟨S, inferInstance, fun j => j.val.1, fun j => j.val.2, ι, fun _ => rfl,
    hind.linearIndependent, hgen, by rw [← hgen, finrank_span_eq_card hind.linearIndependent]⟩

omit [Fintype D] [Fintype L] in
theorem MonomialBasis.independentTail (hi : MonomialBasis K y z l p L)
    (τ : M →ₐ[K] SeqGerm K) {y' : ℕ → Y → K} {z' : ℕ → Z → K} {u : ℕ → D → K}
    (hy : ∀ i, τ (y i) = germMap K (fun n => y' n i))
    (hz : ∀ i, τ (z i) = germMap K (fun n => z' n i))
    (hu : ∀ i, τ (a i) = germMap K (fun n => u n i))
    (r : J → D) (s : J → L)
    (hind : LinearIndependent K (fun j => biMon y z (hi.index (s j)) * a (r j))) :
    IndependentTail (fun n j => u n (r j) * biMon (y' n) (z' n) (hi.index (s j))) := by
  intro c hc
  apply eventual_sum_ne τ _ hind hc
  intro j
  rw [mul_comm, map_mul, hu, germ_biMon τ hy hz]
  exact (map_mul (germMap K) _ _).symm

end OrbitProof
