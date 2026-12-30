module

public import OrbitProof.Filtration.Lift

/-! One basis containing the prescribed coordinate blocks, before choosing a place. -/

@[expose] public noncomputable section

namespace OrbitProof

open Matrix Module Submodule

variable {Y Z K M D R J : Type} [Fintype Y] [Fintype Z] [Fintype J] [Fintype D]
  [Fintype R] [Field K] [Field M] [Algebra K M]

theorem monomial_basis (K : Type) [Field K] [Algebra K M] (y : Y → M) (z : Z → M) (L P : ℕ) :
    ∃ u : Fin (finrank K (biSpan K y z L P)) → ↥(exponentBox Y Z L P),
      LinearIndependent K (fun i ↦ biMon y z (u i)) ∧
      span K (Set.range (fun i ↦ biMon y z (u i))) = biSpan K y z L P := by
  classical
  let v (a : ↥(exponentBox Y Z L P)) := biMon y z a
  obtain ⟨J,f,hf,hs,hi⟩ := exists_linearIndependent' K v
  let : Finite J := Finite.of_injective _ hf
  let : Fintype J := Fintype.ofFinite _
  have he : span K (Set.range (v ∘ f)) = biSpan K y z L P := by
    rw [hs, biSpan, Set.image_eq_range]
    rfl
  have hc : Fintype.card J = finrank K (biSpan K y z L P) := by
    rw [← he, finrank_span_eq_card hi]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨f ∘ e, hi.comp e e.injective, ?_⟩
  exact (congrArg (span K) (e.surjective.range_comp (v ∘ f))).trans he

def productColumn (a : D → M) (u : J → M) (p : D × J) : M := u p.2 * a p.1

omit [Fintype J] in
theorem block_span (a : D → M) {A : Submodule K M} {u : J → M}
    (hs : span K (Set.range u) = A) :
    span K (Set.range (productColumn a u)) = blockSpace a A := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact block_mem a i (hs ▸ subset_span (Set.mem_range_self j))
  rintro _ ⟨w,rfl⟩
  apply Submodule.sum_mem
  intro i _
  have h : (w i : M) ∈ span K (Set.range u) := hs.symm ▸ (w i).property
  change (w i : M) * a i ∈ _
  generalize (w i : M) = x at h ⊢
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨j,rfl⟩ := hx
    exact subset_span (Set.mem_range.mpr ⟨(i,j), rfl⟩)
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | smul _ _ _ h => rw [smul_mul_assoc]; exact smul_mem _ _ h

theorem product_independent (a : D → M) {A : Submodule K M}
    (ha : Function.Injective (blockSum a A)) {u : J → M} (hu : LinearIndependent K u)
    (hs : span K (Set.range u) = A) : LinearIndependent K (productColumn a u) := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg p
  let x (i : D) : A := ⟨∑ j, g (i,j) • u j, Submodule.sum_mem _ (fun j _ ↦
    Submodule.smul_mem _ _ (hs ▸ subset_span (Set.mem_range_self j)))⟩
  have he : blockSum a A x = 0 := by
    rw [Fintype.sum_prod_type] at hg
    change ∑ i, (∑ j, g (i,j) • u j) * a i = 0
    simpa [productColumn, Finset.sum_mul, smul_mul_assoc] using hg
  have hz := ha (he.trans (map_zero _).symm)
  exact hu (fun j ↦ g (p.1,j)) (congrArg Subtype.val (congrFun hz p.1)) p.2

/-- A common set of columns for every place. Every indicated coordinate
occurs with the whole chosen monomial basis, including when the free chart differs. -/
theorem extend_blocks {a : D → M} {A : Submodule K M} (B : R ↪ D)
    (ha : Function.Injective (blockSum (a ∘ B) A)) {u : J → M}
    (hu : LinearIndependent K u) (hs : span K (Set.range u) = A) :
    ∃ s : Set (D × J), (∀ i j, (B i,j) ∈ s) ∧ LinearIndepOn K (productColumn a u) s ∧
      span K (productColumn a u '' s) = blockSpace a A ∧
      ∀ i, a (B i) ≠ 0 ∨ Subsingleton A := by
  classical
  let f : R × J → D × J := fun p ↦ (B p.1,p.2)
  have hf : Function.Injective f := fun _ _ e ↦
    Prod.ext (B.injective (congrArg Prod.fst e)) (congrArg (fun p : D × J ↦ p.2) e)
  have hli : LinearIndepOn K (productColumn a u) (Set.range f) :=
    (linearIndepOn_range_iff hf _).mpr (product_independent (a ∘ B) ha hu hs)
  have hsub := Set.subset_univ (Set.range f)
  refine ⟨hli.extend hsub, fun i j ↦ hli.subset_extend hsub ⟨(i,j), rfl⟩,
    hli.linearIndepOn_extend hsub, ?_, ?_⟩
  · rw [hli.span_image_extend_eq_span_image hsub, Set.image_univ, block_span a hs]
  · intro i
    by_cases h : a (B i) = 0
    · right
      have hz (x : A) : x = 0 := by
        have e : blockSum (a ∘ B) A (Pi.single i x) = 0 := by
          rw [block_single]; simp [h]
        have eq := ha (e.trans (map_zero _).symm)
        simpa using congrFun eq i
      exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
    · exact .inl h

end OrbitProof
