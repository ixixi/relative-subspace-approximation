module

public import OrbitProof.Pivot.Comparison
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Grouping basis sequences by their scales

Only the ground-field kernel of the first limit map is used. Each recursive
call has strictly smaller dimension. There is no topology on the ground field
in the hypotheses.
-/

@[expose] public section

open Module Filter Topology Asymptotics

namespace OrbitProof

variable {k V I J : Type*} [Field k] [Algebra k ℂ]

namespace Scales

noncomputable def reindex {w : I → ℕ → ℂ} (S : Scales k w) (e : I ≃ J) :
    Scales k (fun i => w (e.symm i)) where
  level i := S.level (e.symm i)
  size := S.size
  lim i := S.lim (e.symm i)
  pos := S.pos
  conv i := S.conv (e.symm i)
  sep _ _ := S.sep _ _
  indep h := (S.indep h).comp (fun i => ⟨e.symm i.val, i.property⟩)
    (fun _ _ he => Subtype.ext (e.symm.injective (congrArg Subtype.val he)))

theorem size_isBigO {w : I → ℕ → ℂ} (S : Scales k w) (i : I) :
    (fun n => (S.size (S.level i) n : ℂ)) =O[atTop] w i := by
  have hi : S.lim i ≠ 0 := (S.indep (S.level i)).ne_zero ⟨i, rfl⟩
  apply isBigO_of_div_tendsto_nhds _ ((S.lim i)⁻¹)
  · change Tendsto (fun n => (S.size (S.level i) n : ℂ) / w i n) _ _
    simpa only [inv_div] using (S.conv i).inv₀ hi
  · filter_upwards [(S.conv i).eventually_ne hi] with n hn hw
    exact False.elim (hn (by rw [hw, zero_div]))

theorem indep_sum {u : I → ℂ} {v : J → ℂ} {g : J → ℕ}
    (hu : LinearIndependent k u)
    (hv : ∀ h, LinearIndependent k (fun i : {i // g i = h} => v i))
    (h : ℕ) :
    LinearIndependent k (fun i : {i : I ⊕ J //
      Sum.elim (fun _ => 0) (fun j => g j + 1) i = h} => Sum.elim u v i.val) := by
  cases h with
  | zero =>
    let e : {i : I ⊕ J // Sum.elim (fun _ => 0) (fun j => g j + 1) i = 0} → I
      | ⟨.inl i, _⟩ => i
      | ⟨.inr _, h⟩ => by simp at h
    have he : Function.Injective e := by
      rintro ⟨i | j, hi⟩ ⟨a | b, ha⟩ h
      · exact Subtype.ext (congrArg Sum.inl (show i = a from h))
      · exact (Nat.succ_ne_zero _ ha).elim
      · exact (Nat.succ_ne_zero _ hi).elim
      · exact (Nat.succ_ne_zero _ hi).elim
    convert! hu.comp e he using 1
    funext p
    rcases p with ⟨i | j, hi⟩
    · rfl
    · simp at hi
  | succ h =>
    let e : {i : I ⊕ J // Sum.elim (fun _ => 0) (fun j => g j + 1) i = h + 1} →
        {i // g i = h}
      | ⟨.inl _, he⟩ => by simp at he
      | ⟨.inr j, he⟩ => ⟨j, by simpa using he⟩
    have he : Function.Injective e := by
      rintro ⟨i | j, hi⟩ ⟨a | b, ha⟩ h'
      · exact (Nat.succ_ne_zero _ hi.symm).elim
      · exact (Nat.succ_ne_zero _ hi.symm).elim
      · exact (Nat.succ_ne_zero _ ha.symm).elim
      · exact Subtype.ext (congrArg Sum.inr (show j = b from congrArg Subtype.val h'))
    convert! (hv h).comp e he using 1
    funext p
    rcases p with ⟨i | j, hi⟩
    · simp at hi
    · rfl

/-- Place one independent group above a family that vanishes at its scale. -/
noncomputable def prepend {w : J → ℕ → ℂ} (S : Scales k w)
    {x : I → ℕ → ℂ} {s : ℕ → ℝ} {u : I → ℂ}
    (hs : ∀ n, 0 < s n) (hu : LinearIndependent k u)
    (hx : ∀ i, Tendsto (fun n => x i n / (s n : ℂ)) atTop (𝓝 (u i)))
    (hw : ∀ j, Tendsto (fun n => w j n / (s n : ℂ)) atTop (𝓝 0)) :
    Scales k (Sum.elim x w) where
  level := Sum.elim (fun _ => 0) (fun j => S.level j + 1)
  size h := Nat.casesOn h s S.size
  lim := Sum.elim u S.lim
  pos h := by cases h; exact hs; exact S.pos _
  conv i := by cases i; exact hx _; exact S.conv _
  sep := by
    rintro (i | j) (a | b) h
    · exact (lt_irrefl _ h).elim
    · have ho := isLittleO_of_tendsto (f := w b) (g := fun n => (s n : ℂ))
        (fun n hn => (Complex.ofReal_ne_zero.mpr (hs n).ne' hn).elim) (hw b)
      exact (S.size_isBigO b).trans_isLittleO ho
    · exact (Nat.not_lt_zero _ h).elim
    · exact S.sep j b (Nat.lt_of_succ_lt_succ h)
  indep := indep_sum hu S.indep

end Scales

variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]

private theorem firstScale [Nontrivial V] (x : ℕ → V →ₗ[k] ℂ)
    (hx : ∀ v ≠ 0, ∀ᶠ n in atTop, x n v ≠ 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧
      ∃ L : V →ₗ[k] ℂ, L ≠ 0 ∧ ∀ v,
        Tendsto (fun n => x (φ n) v / (s n : ℂ)) atTop (𝓝 (L v)) := by
  classical
  let B := Module.finBasis k V
  let X (n : ℕ) := fun i => x n (B i)
  let Y (n : ℕ) := ((‖X n‖ : ℂ)⁻¹) • X n
  have hx' : ∀ᶠ n in atTop, X n ≠ 0 := by
    let i : Fin (finrank k V) := ⟨0, Module.finrank_pos⟩
    filter_upwards [hx (B i) (B.ne_zero i)] with n hn
    exact fun he => hn (congrFun he i)
  have hy : ∃ᶠ n in atTop, Y n ∈ Metric.sphere 0 1 := by
    apply Eventually.frequently
    filter_upwards [hx'] with n hn
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℂ) hn
  obtain ⟨y, hy₁, φ, hφ, hlim⟩ := (isCompact_sphere 0 1).tendsto_subseq' hy
  rw [Metric.mem_sphere, dist_zero_right] at hy₁
  let L := B.constr k y
  let s := fun n => if X (φ n) = 0 then (1 : ℝ) else ‖X (φ n)‖
  have hs : ∀ n, 0 < s n := by
    intro n
    unfold s
    split
    · exact one_pos
    · exact norm_pos_iff.mpr ‹_›
  have hB : ∀ i, Tendsto (fun n => x (φ n) (B i) / (s n : ℂ)) atTop (𝓝 (L (B i))) := by
    intro i
    rw [show L (B i) = y i from B.constr_basis k y i]
    apply (tendsto_pi_nhds.mp hlim i).congr'
    filter_upwards [hφ.tendsto_atTop.eventually hx'] with n hn
    change Y (φ n) i = _
    simp [s, hn, Y, div_eq_inv_mul]
    rfl
  refine ⟨φ, hφ, s, hs, L, ?_, ?_⟩
  · intro hz
    have : y = 0 := (B.constr k).injective (hz.trans (map_zero _).symm)
    simp [this] at hy₁
  · intro v
    rw [← B.sum_repr v]
    simp only [map_sum, map_smul, Algebra.smul_def, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    have hsum := tendsto_finsetSum Finset.univ (fun i _ =>
      (hB i).const_mul (algebraMap k ℂ (B.repr v i)))
    simpa only [div_eq_mul_inv] using hsum

private theorem scalesAux (d : ℕ) (hdim : finrank k V = d) (x : ℕ → V →ₗ[k] ℂ)
    (hx : ∀ v ≠ 0, ∀ᶠ n in atTop, x n v ≠ 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B : Basis (Fin (finrank k V)) k V,
      Nonempty (Scales k (fun i n => x (φ n) (B i))) := by
  classical
  induction d using Nat.strong_induction_on generalizing V with
  | h d ih =>
    by_cases hd : d = 0
    · subst d
      refine ⟨id, strictMono_id, Module.finBasis k V, ⟨?_⟩⟩
      letI : IsEmpty (Fin (finrank k V)) := by rw [hd]; infer_instance
      exact {
        level := isEmptyElim
        size := fun _ _ => 1
        lim := isEmptyElim
        pos := fun _ _ => one_pos
        sep := fun i => isEmptyElim i
        conv := fun i => isEmptyElim i
        indep := fun _ => linearIndependent_empty_type }
    have : Nontrivial V := Module.finrank_pos_iff.mp (show 0 < finrank k V by omega)
    obtain ⟨φ, hφ, s, hs, L, hL, hlim⟩ := firstScale x hx
    have hlt : finrank k L.ker < d := by
      rw [← hdim, ← finrank_top k V]
      exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr
        (fun he => hL (LinearMap.ker_eq_top.mp he)))
    let y : ℕ → L.ker →ₗ[k] ℂ := fun n => (x (φ n)).domRestrict L.ker
    have hy : ∀ v ≠ 0, ∀ᶠ n in atTop, y n v ≠ 0 := by
      intro v hv
      exact hφ.tendsto_atTop.eventually (hx v (fun h => hv (Subtype.ext h)))
    obtain ⟨ψ, hψ, A, ⟨S⟩⟩ := ih _ hlt rfl y hy
    obtain ⟨U, hU⟩ := L.ker.exists_isCompl
    let B := Module.finBasis k U
    let F := (B.prod A).map (U.prodEquivOfIsCompl L.ker hU.symm)
    have hB : LinearIndependent k (fun i => L (B i)) := by
      have hi : (L.domRestrict U).ker = ⊥ := by
        apply eq_bot_iff.mpr
        intro v hv
        change v = 0
        exact (Subtype.ext
          (Submodule.disjoint_def.mp hU.disjoint v hv v.property))
      exact B.linearIndependent.map' _ hi
    let T := S.prepend (x := fun i n => x (φ (ψ n)) (B i))
      (s := s ∘ ψ) (fun _ => hs _) hB
      (fun i => (hlim (B i)).comp hψ.tendsto_atTop)
      (fun j => by
        have h := (hlim (A j)).comp hψ.tendsto_atTop
        rw [show L (A j) = 0 from (A j).property] at h
        exact h)
    let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis F).symm
    refine ⟨φ ∘ ψ, hφ.comp hψ, F.reindex e, ⟨?_⟩⟩
    have he : (fun i n => x ((φ ∘ ψ) n) (F.reindex e i)) =
        (fun i => Sum.elim (fun j n => x (φ (ψ n)) (B j))
          (fun j n => y (ψ n) (A j)) (e.symm i)) := by
      funext i n
      simp only [Basis.reindex_apply, F, Basis.map_apply, Basis.prod_apply,
        Submodule.coe_prodEquivOfIsCompl', Function.comp_apply]
      cases e.symm i <;> simp [y]
    rw [he]
    exact T.reindex e

/-- Scale decomposition for a finite-dimensional space of evaluated columns.
The eventual nonvanishing hypothesis is pointwise in the *fixed* vector.
It need not hold simultaneously over the whole space at a single time. -/
theorem scales (x : ℕ → V →ₗ[k] ℂ)
    (hx : ∀ v ≠ 0, ∀ᶠ n in atTop, x n v ≠ 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ B : Basis (Fin (finrank k V)) k V,
      Nonempty (Scales k (fun i n => x (φ n) (B i))) := by
  exact scalesAux _ rfl x hx

end OrbitProof
