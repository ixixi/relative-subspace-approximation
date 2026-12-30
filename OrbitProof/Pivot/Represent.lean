module

public import OrbitProof.Pivot.DetPolynomial
public import OrbitProof.Filtration.Evaluation

/-!
# Bounded polynomial representatives

A relation chosen in the lower filtered space can depend on the integer
sequence through the choice of its coefficients. Its polynomial variables,
however, are only the two auxiliary blocks.
-/

@[expose] public noncomputable section

namespace OrbitProof

open Filter MvPolynomial TensorProduct

variable {Y Z K M : Type} [Field K] [Field M] [Algebra K M]

private theorem bounded_pow {p : MvPolynomial (Y ⊕ Z) K} {d u : ℕ}
    (h : BiBound d u p) (n : ℕ) : BiBound (n*d) (n*u) (p^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (BiBound.one (D := 0*d) (U := 0*u))
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact ih.mul h

private theorem bounded_prod {A : Type} (s : Finset A) (f : A → MvPolynomial (Y ⊕ Z) K)
    (d u : A → ℕ) (h : ∀ i, BiBound (d i) (u i) (f i)) :
    BiBound (∑ i ∈ s, d i) (∑ i ∈ s, u i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact BiBound.one
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

variable [Fintype Y] [Fintype Z]

theorem biSpan_exists_polynomial {d u : ℕ} {y : Y → M} {z : Z → M}
    {x : M} (hx : x ∈ biSpan K y z d u) :
    ∃ p : MvPolynomial (Y ⊕ Z) K, BiBound d u p ∧ aeval (Sum.elim y z) p = x := by
  induction hx using Submodule.span_induction with
  | zero =>
    exact ⟨0, by simpa using (BiBound.const (D := d) (U := u) (Y := Y) (Z := Z) (0 : K)),
      map_zero _⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨q, hq, rfl⟩ := hq
    exact ⟨p+q, hp.add hq, map_add ..⟩
  | smul c _ _ hp =>
    obtain ⟨p, hp, rfl⟩ := hp
    refine ⟨C c * p, ?_, by simp [Algebra.smul_def]⟩
    simpa using (BiBound.const (D := 0) (U := 0) c).mul hp
  | mem _ h =>
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨ha₁, ha₂⟩ := mem_exponentBox.mp ha
    have h₁ := bounded_prod Finset.univ (fun i => (X (.inl i) : MvPolynomial (Y ⊕ Z) K)^a.1 i)
      a.1 (fun _ => 0) (fun i => by simpa using (bounded_pow
        (BiBound.left (K := K) (Z := Z) i) (a.1 i)))
    have h₂ := bounded_prod Finset.univ (fun j => (X (.inr j) : MvPolynomial (Y ⊕ Z) K)^a.2 j)
      (fun _ => 0) a.2 (fun j => by simpa using (bounded_pow
        (BiBound.right (K := K) (Y := Y) j) (a.2 j)))
    refine ⟨_, (h₁.mul h₂).mono ?_ ?_, by simp [biMon]⟩
    · simpa using ha₁
    · simpa using ha₂

variable {E : IntermediateField ℚ ℂ} {Ω : IntermediateField k ℂ} [Algebra E M]

theorem TensorPolynomial.of_mem_biSpan (τ : M →ₐ[E] SeqGerm E)
    {y : Y → M} {z : Z → M} {y' : ℕ → Y → E} {z' : ℕ → Z → E}
    (hy : ∀ i, τ (y i) = germMap E (fun n => y' n i))
    (hz : ∀ i, τ (z i) = germMap E (fun n => z' n i))
    {x : M} {v : ℕ → E} {d u : ℕ} (hv : τ x = germMap E v)
    (hx : x ∈ biSpan E y z d u) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TensorPolynomial (fun n => Sum.elim (y' (φ n)) (z' (φ n))) d u
      (fun n => (1 : Ω) ⊗ₜ[k] (v (φ n) : ℂ)) := by
  obtain ⟨p, hp, rfl⟩ := biSpan_exists_polynomial hx
  have he := germMap_eq.mp (hv.symm.trans (germ_aeval_sum τ hy hz p))
  refine ⟨Unit, inferInstance, fun _ => 1, fun _ => p, fun _ => hp, ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually he] with n hn
  simp [hn]

end OrbitProof
