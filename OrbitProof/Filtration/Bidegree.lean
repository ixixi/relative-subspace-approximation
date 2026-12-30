module

public import OrbitProof.Filtration.Greedy

/-! Bidegree spaces in an arbitrary field extension. -/

@[expose] public noncomputable section

namespace OrbitProof

open Module Submodule Finset

variable {Y Z M : Type} [Fintype Y] [Fintype Z] [Field M]
variable (K : Type) [Field K] [Algebra K M]

/-- Monomial exponents for two separate total-degree cutoffs. -/
def exponentBox (Y Z : Type) [Fintype Y] [Fintype Z] (L P : ℕ) :
    Finset ((Y → ℕ) × (Z → ℕ)) := by
  classical
  have h (I : Type) [Fintype I] (n : ℕ) : {a : I → ℕ | ∑ i, a i ≤ n}.Finite := by
    apply (Set.Finite.pi' fun _ : I ↦ Set.finite_le_nat n).subset
    intro a ha i
    exact (single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans ha
  exact ((h Y L).prod (h Z P)).toFinset

theorem mem_exponentBox {x : (Y → ℕ) × (Z → ℕ)} {L P : ℕ} :
    x ∈ exponentBox Y Z L P ↔ (∑ i, x.1 i) ≤ L ∧ (∑ j, x.2 j) ≤ P := by
  unfold exponentBox
  rw [Set.Finite.mem_toFinset]
  rfl

def biMon (y : Y → M) (z : Z → M) (a : (Y → ℕ) × (Z → ℕ)) : M :=
  (∏ i, y i ^ a.1 i) * (∏ j, z j ^ a.2 j)

def biSpan (y : Y → M) (z : Z → M) (L P : ℕ) : Submodule K M :=
  span K (biMon y z '' (exponentBox Y Z L P : Set ((Y → ℕ) × (Z → ℕ))))

instance biSpan_finite (y : Y → M) (z : Z → M) (L P : ℕ) :
    Module.Finite K (biSpan K y z L P) :=
  Module.Finite.span_of_finite K ((exponentBox Y Z L P).finite_toSet.image _)

theorem biMon_mem (y : Y → M) (z : Z → M)
    {a : (Y → ℕ) × (Z → ℕ)} {L P : ℕ}
    (ha : ∑ i, a.1 i ≤ L) (hb : ∑ i, a.2 i ≤ P) :
    biMon y z a ∈ biSpan K y z L P :=
  subset_span ⟨a, mem_exponentBox.mpr ⟨ha, hb⟩, rfl⟩

theorem biSpan_one (y : Y → M) (z : Z → M) (L P : ℕ) :
    (1 : M) ∈ biSpan K y z L P := by
  simpa [biMon] using biMon_mem K y z (a := (0, 0)) (L := L) (P := P) (by simp) (by simp)

theorem biSpan_pos (y : Y → M) (z : Z → M) (L P : ℕ) :
    0 < finrank K (biSpan K y z L P) := by
  let u : biSpan K y z L P := ⟨1, biSpan_one K y z L P⟩
  have h : u ≠ 0 := fun he ↦ one_ne_zero (congrArg Subtype.val he : (1 : M) = 0)
  let : Nontrivial (biSpan K y z L P) := ⟨u, 0, h⟩
  exact finrank_pos

theorem biSpan_mono (y : Y → M) (z : Z → M) {L P L' P' : ℕ}
    (h : L ≤ L') (g : P ≤ P') :
    biSpan K y z L P ≤ biSpan K y z L' P' := by
  refine span_mono (Set.image_mono fun a ha ↦ ?_)
  obtain ⟨h₁, h₂⟩ := mem_exponentBox.mp ha
  exact mem_exponentBox.mpr ⟨h₁.trans h, h₂.trans g⟩

theorem biSpan_comm (y : Y → M) (z : Z → M) (L P : ℕ) :
    biSpan K y z L P = biSpan K z y P L := by
  unfold biSpan
  congr 1
  ext x
  constructor <;> rintro ⟨⟨a,b⟩, h, rfl⟩ <;>
    exact ⟨(b,a), mem_exponentBox.mpr (mem_exponentBox.mp h).symm,
      by simp [biMon, mul_comm]⟩

theorem biMon_add (y : Y → M) (z : Z → M) (a b : (Y → ℕ) × (Z → ℕ)) :
    biMon y z (a + b) = biMon y z a * biMon y z b := by
  simp only [biMon, Prod.fst_add, Prod.snd_add, Pi.add_apply, pow_add, prod_mul_distrib]
  ring

theorem biSpan_mul {y : Y → M} {z : Z → M} {L P L' P' : ℕ} {u v : M}
    (hu : u ∈ biSpan K y z L P) (hv : v ∈ biSpan K y z L' P') :
    u * v ∈ biSpan K y z (L+L') (P+P') := by
  induction hu using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | smul a x _ h => rw [smul_mul_assoc]; exact smul_mem _ _ h
  | mem _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction hv using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | smul c x _ h => rw [mul_smul_comm]; exact smul_mem _ _ h
    | mem _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      rw [← biMon_add]
      obtain ⟨h₁,h₂⟩ := mem_exponentBox.mp ha
      obtain ⟨h₃,h₄⟩ := mem_exponentBox.mp hb
      apply biMon_mem <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, sum_add_distrib]
      · exact Nat.add_le_add h₁ h₃
      · exact Nat.add_le_add h₂ h₄

namespace Filtration

/-- Give unused degree its own coordinate. This works even for an empty group. -/
def weight (n : ℕ) (a : (Y → ℕ) × (Z → ℕ)) : Option Y → ℕ
  | none => n - ∑ i, a.1 i
  | some i => a.1 i

theorem sum_weight {n m : ℕ} {a : (Y → ℕ) × (Z → ℕ)}
    (ha : a ∈ exponentBox Y Z n m) : ∑ i, weight n a i = n := by
  rw [Fintype.sum_option]
  exact Nat.sub_add_cancel (mem_exponentBox.mp ha).1

theorem step (y : Y → M) (z : Z → M) (n m : ℕ) :
    finrank K (biSpan K y z (n+1) m) * (n+1) ≤
      finrank K (biSpan K y z n m) * (n + Fintype.card Y + 1) := by
  classical
  obtain ⟨o, hw⟩ := exists_wellFoundedLT (Y ⊕ Z)
  let key (a : ((Y → ℕ) × (Z → ℕ))) : Lex ((Y ⊕ Z) → ℕ) := toLex (Sum.elim a.1 a.2)
  have hkey : Function.Injective key := by
    intro a b h
    have h' := congrArg ofLex h
    exact Prod.ext (funext fun i ↦ congrFun h' (.inl i)) (funext fun i ↦ congrFun h' (.inr i))
  let ord : LinearOrder ((Y → ℕ) × (Z → ℕ)) := LinearOrder.lift' key hkey
  let e : Option Y → ((Y → ℕ) × (Z → ℕ))
    | none => 0
    | some i => (Pi.single i 1, 0)
  let g (i : Option Y) (a : ((Y → ℕ) × (Z → ℕ))) : ((Y → ℕ) × (Z → ℕ)) := a + e i
  have hg (i) : @StrictMono ((Y → ℕ) × (Z → ℕ)) ((Y → ℕ) × (Z → ℕ)) ord.toPreorder ord.toPreorder (g i) := by
    intro a b hab
    have he (u : ((Y → ℕ) × (Z → ℕ))) : key (g i u) = key u + key (e i) := by
      apply ofLex.injective
      funext k
      cases k <;> rfl
    change key (g i a) < key (g i b)
    rw [he, he]
    exact add_lt_add_left (show key a < key b from hab) _
  have deg (a : ((Y → ℕ) × (Z → ℕ))) (i : Y) :
      ∑ j, (g (some i) a).1 j = (∑ j, a.1 j) + 1 := by
    simp [g, e, Pi.single_apply, sum_add_distrib]
  have hbox (i) (a : ((Y → ℕ) × (Z → ℕ))) (ha : a ∈ exponentBox Y Z n m) :
      g i a ∈ exponentBox Y Z (n+1) m := by
    obtain ⟨h₁,h₂⟩ := mem_exponentBox.mp ha
    cases i with
    | none => simpa [g, e, mem_exponentBox, h₂] using Nat.le_succ_of_le h₁
    | some i =>
      rw [mem_exponentBox, deg]
      exact ⟨Nat.succ_le_succ h₁, by simpa [g, e]⟩
  let s := kept K (biMon y z) (exponentBox Y Z n m)
  let t := kept K (biMon y z) (exponentBox Y Z (n+1) m)
  have heq (i) (a : ((Y → ℕ) × (Z → ℕ))) (ha : a ∈ s) :
      weight (n+1) (g i a) i = weight n a i + 1 := by
    have h := (mem_exponentBox.mp ((mem_kept K _).mp ha).1).1
    cases i with
    | none => simp [g, e, weight]; omega
    | some i => simp [g, e, weight]
  have down (i) (a : ((Y → ℕ) × (Z → ℕ))) (ha : a ∈ t) (hpos : 0 < weight (n+1) a i) :
      ∃ b ∈ s, g i b = a := by
    obtain ⟨h₁,h₂⟩ := mem_exponentBox.mp ((mem_kept K _).mp ha).1
    obtain ⟨b,hb,he⟩ : ∃ b ∈ exponentBox Y Z n m, g i b = a := by
      cases i with
      | none =>
        simp only [weight] at hpos
        exact ⟨a, mem_exponentBox.mpr ⟨by omega, h₂⟩, by simp [g,e]⟩
      | some i =>
        let b : ((Y → ℕ) × (Z → ℕ)) := (a.1 - Pi.single i 1, a.2)
        have he : g (some i) b = a := by
          refine Prod.ext (tsub_add_cancel_of_le ?_) (add_zero _)
          intro j
          by_cases hji : j = i
          · subst j; simpa [weight, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero] using hpos
          · simp [Pi.single_eq_of_ne hji]
        have hd := deg b i
        rw [he] at hd
        exact ⟨b, mem_exponentBox.mpr ⟨by omega, h₂⟩, he⟩
    refine ⟨b, ?_, he⟩
    exact kept_predecessor K (biMon y z) hb (g i) (hg i) (hbox i) (biMon y z (e i))
      (fun x ↦ (biMon_add y z x (e i)).trans (mul_comm _ _)) (he.symm ▸ ha)
  have h := shadow s t n (weight n) (weight (n+1))
    (fun _ ha ↦ sum_weight ((mem_kept K _).mp ha).1)
    (fun _ ha ↦ sum_weight ((mem_kept K _).mp ha).1) g
    (fun i _ _ h ↦ add_right_cancel h) heq down
  unfold s t at h
  rw [kept_card, kept_card, Fintype.card_option, ← Nat.add_assoc] at h
  exact h

end Filtration

end OrbitProof
