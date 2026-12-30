module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Separation of scales and permitted columns

Only the zero versus nonzero dichotomy of each ratio matters. We extract it
directly, allowing unbounded ratios and never dividing by a column value.
-/

@[expose] public section

open Filter Asymptotics Topology

namespace OrbitProof

variable {W J : Type*}

/-- Grouped basis values along the current subsequence. The ground field
is also the field of independence of the normalized limits in a group. -/
structure Scales (k : Type*) [Field k] [Algebra k ℂ] (w : W → ℕ → ℂ) where
  level : W → ℕ
  size : ℕ → ℕ → ℝ
  lim : W → ℂ
  pos : ∀ h n, 0 < size h n
  sep : ∀ i j, level i < level j →
    (fun n => (size (level j) n : ℂ)) =o[atTop] fun n => (size (level i) n : ℂ)
  conv : ∀ i, Tendsto (fun n => w i n / (size (level i) n : ℂ)) atTop (𝓝 (lim i))
  indep : ∀ h, LinearIndependent k (fun i : {i // level i = h} => lim i)

theorem compareSubseq {ι : Type*} (s : Finset ι) (f g : ι → ℕ → ℂ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s,
      (f i ∘ φ) =O[atTop] (g i ∘ φ) ∨ (g i ∘ φ) =o[atTop] (f i ∘ φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    by_cases ha : (g a ∘ φ) =o[atTop] (f a ∘ φ)
    · refine ⟨φ, hφ, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact .inr ha
      · exact h i hi'
    rw [isLittleO_iff] at ha
    push Not at ha
    obtain ⟨c, hc, hfail⟩ := ha
    obtain ⟨ψ, hψ, hbound⟩ := extraction_of_frequently_atTop hfail
    refine ⟨φ ∘ ψ, hφ.comp hψ, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · left
      apply isBigO_iff.mpr
      refine ⟨c⁻¹, Eventually.of_forall fun n => ?_⟩
      rw [le_inv_mul_iff₀ hc]
      exact (hbound n).le
    · exact (h i hi').imp (fun hh => hh.comp_tendsto hψ.tendsto_atTop)
        (fun hh => hh.comp_tendsto hψ.tendsto_atTop)

namespace Scales

variable {k : Type*} [Field k] [Algebra k ℂ] {w : W → ℕ → ℂ}

noncomputable def denom (S : Scales k w) (b : ℕ → ℂ) (i : W) (n : ℕ) : ℂ :=
  b n * (S.size (S.level i) n : ℂ)

def allowed (S : Scales k w) (b : ℕ → ℂ) (u : J → ℕ → ℂ) (φ : ℕ → ℕ)
    (h : ℕ) : Set J :=
  {j | ∃ i, S.level i ≤ h ∧ (S.denom b i ∘ φ) =O[atTop] (u j ∘ φ)}

theorem monotone (S : Scales k w) (b : ℕ → ℂ) (u : J → ℕ → ℂ) (φ : ℕ → ℕ) :
    Monotone (S.allowed b u φ) := by
  rintro h h' hh' j ⟨i, hi, hij⟩
  exact ⟨i, hi.trans hh', hij⟩

theorem isBigO_of_allowed (S : Scales k w) {b : ℕ → ℂ} {u : J → ℕ → ℂ}
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {i : W} {j : J}
    (hj : j ∈ S.allowed b u φ (S.level i)) :
    (S.denom b i ∘ φ) =O[atTop] (u j ∘ φ) := by
  obtain ⟨l, hl, hlj⟩ := hj
  rcases hl.eq_or_lt with he | hlt
  · have eq : S.denom b l = S.denom b i := by funext n; simp [denom, he]
    rwa [← eq]
  · exact (((isBigO_refl b atTop).mul (S.sep l i hlt).isBigO).comp_tendsto
      hφ.tendsto_atTop).trans hlj

theorem isBigO_values (S : Scales k w) (b : ℕ → ℂ) (i : W) :
    (fun n => b n * w i n) =O[atTop] S.denom b i := by
  have h := isBigO_of_div_tendsto_nhds (f := w i)
    (g := fun n => (S.size (S.level i) n : ℂ)) (Eventually.of_forall fun n he =>
      False.elim ((S.pos _ n).ne' (Complex.ofReal_eq_zero.mp he))) _ (S.conv i)
  exact (isBigO_refl b atTop).mul h

end Scales
end OrbitProof
