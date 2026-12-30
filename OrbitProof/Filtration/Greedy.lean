module

public import Mathlib

/-! A greedy basis and the weighted shadow inequality used for monomial counts. -/

@[expose] public noncomputable section

namespace OrbitProof.Filtration

open Submodule Module Finset

variable {ι K M : Type} [Field K] [Field M] [Algebra K M]

section Greedy

variable (K) [LinearOrder ι] (v : ι → M)

/-- Earlier generators are tested before taking their span. -/
def kept (s : Finset ι) : Finset ι := by
  classical
  exact s.filter fun i ↦ v i ∉ span K (v '' {j | j ∈ s ∧ j < i})

theorem mem_kept {s : Finset ι} {i : ι} :
    i ∈ kept K v s ↔ i ∈ s ∧ v i ∉ span K (v '' {j | j ∈ s ∧ j < i}) := by
  classical
  exact mem_filter

theorem kept_basis (s : Finset ι) :
    LinearIndepOn K v ↑(kept K v s) ∧
      span K (v '' ↑(kept K v s)) = span K (v '' (s : Set ι)) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp [kept]
  | insert a s lt ih =>
    have na : a ∉ s := fun h ↦ (lt a h).false
    have eq (x : ι) (hx : x ∈ s) :
        {j | j ∈ insert a s ∧ j < x} = {j | j ∈ s ∧ j < x} := by
      ext j
      simp only [Set.mem_ofPred_eq, mem_insert]
      exact ⟨fun h ↦ ⟨h.1.resolve_left (fun e ↦ (not_lt_of_ge (lt x hx).le) (e ▸ h.2)),
        h.2⟩, fun h ↦ ⟨.inr h.1, h.2⟩⟩
    have eqa : {j | j ∈ insert a s ∧ j < a} = (s : Set ι) := by
      ext j
      simp only [Set.mem_ofPred_eq, mem_insert, mem_coe]
      exact ⟨fun h ↦ h.1.resolve_left h.2.ne, fun h ↦ ⟨.inr h, lt j h⟩⟩
    have old (x : ι) (hne : x ≠ a) :
        x ∈ kept K v (insert a s) ↔ x ∈ kept K v s := by
      rw [mem_kept, mem_kept, mem_insert, or_iff_right hne]
      exact and_congr_right fun h ↦ by rw [eq x h]
    by_cases h : v a ∈ span K (v '' (s : Set ι))
    · have e : kept K v (insert a s) = kept K v s := by
        ext x
        by_cases he : x = a
        · subst x; rw [mem_kept, eqa, mem_kept]; simp [na, h]
        · exact old x he
      rw [e, ih.2, coe_insert, Set.image_insert_eq, span_insert_eq_span h]
      exact ⟨ih.1, rfl⟩
    · have e : kept K v (insert a s) = insert a (kept K v s) := by
        ext x
        by_cases he : x = a
        · subst x; rw [mem_kept, eqa]; simp [h]
        · simpa [he] using old x he
      have nk : a ∉ (↑(kept K v s) : Set ι) := fun ha ↦ na ((mem_kept K v).mp ha).1
      rw [e, coe_insert, linearIndepOn_insert nk, coe_insert, Set.image_insert_eq,
        Set.image_insert_eq, span_insert, span_insert, ih.2]
      exact ⟨⟨ih.1, h⟩, rfl⟩

theorem kept_card (s : Finset ι) :
    (kept K v s).card = finrank K (span K (v '' (s : Set ι))) := by
  obtain ⟨hli, hs⟩ := kept_basis K v s
  rw [← hs, Set.image_eq_range, finrank_span_eq_card hli.linearIndependent]
  exact (Fintype.card_coe _).symm

/-- Dividing a kept label by a common factor retains it whenever all
predecessors stay earlier after multiplication by that factor. -/
theorem kept_predecessor {s t : Finset ι} {x : ι} (hx : x ∈ s)
    (g : ι → ι) (hm : StrictMono g) (hg : ∀ i ∈ s, g i ∈ t)
    (c : M) (hc : ∀ i, v (g i) = c * v i)
    (hk : g x ∈ kept K v t) : x ∈ kept K v s := by
  refine (mem_kept K v).mpr ⟨hx, fun h ↦ ((mem_kept K v).mp hk).2 ?_⟩
  rw [hc]
  generalize v x = w at h ⊢
  induction h using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i, hi, rfl⟩ := hz
    rw [← hc]
    exact subset_span ⟨g i, ⟨hg i hi.1, hm hi.2⟩, rfl⟩
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul a z _ h => rw [mul_smul_comm]; exact smul_mem _ _ h

end Greedy

/-- The weight in each direction can be summed by extending every lower
index in that direction. Zero-weight terms do not need a predecessor. -/
theorem shadow {I J : Type} [Fintype I] (s t : Finset J) (n : ℕ)
    (w u : J → I → ℕ) (hs : ∀ x ∈ s, ∑ i, w x i = n)
    (ht : ∀ x ∈ t, ∑ i, u x i = n + 1)
    (g : I → J → J) (hgi : ∀ i, Function.Injective (g i))
    (hw : ∀ i, ∀ x ∈ s, u (g i x) i = w x i + 1)
    (hdown : ∀ i, ∀ x ∈ t, 0 < u x i → ∃ y ∈ s, g i y = x) :
    t.card * (n + 1) ≤ s.card * (n + Fintype.card I) := by
  classical
  have step (i : I) : ∑ x ∈ t, u x i ≤ ∑ x ∈ s, (w x i + 1) := by
    calc
      _ = ∑ x ∈ t.filter (fun x ↦ 0 < u x i), u x i := by
        refine (Finset.sum_subset (filter_subset _ _) ?_).symm
        intro x hx hn
        simp only [mem_filter, hx, true_and, not_lt, nonpos_iff_eq_zero] at hn
        exact hn
      _ ≤ ∑ x ∈ s.image (g i), u x i := by
        apply sum_le_sum_of_subset
        intro x h
        obtain ⟨ht', hpos⟩ := mem_filter.mp h
        exact mem_image.mpr (hdown i x ht' hpos)
      _ = _ := by
        rw [sum_image (hgi i).injOn]
        exact sum_congr rfl (hw i)
  calc
    _ = ∑ x ∈ t, ∑ i, u x i := by
      rw [sum_congr rfl ht, sum_const, smul_eq_mul]
    _ = ∑ i, ∑ x ∈ t, u x i := sum_comm
    _ ≤ ∑ i, ∑ x ∈ s, (w x i + 1) := sum_le_sum fun i _ ↦ step i
    _ = ∑ x ∈ s, ∑ i, (w x i + 1) := sum_comm
    _ = _ := by
      have he (x) (hx : x ∈ s) : ∑ i, (w x i + 1) = n + Fintype.card I := by
        simp [sum_add_distrib, hs x hx]
      rw [sum_congr rfl he, sum_const, smul_eq_mul]

end OrbitProof.Filtration
