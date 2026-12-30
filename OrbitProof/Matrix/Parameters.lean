module

public import OrbitProof.Matrix.Retained
public import OrbitProof.Matrix.Truncate

/-! The uniform product bound, including arbitrary integer numerators. -/

@[expose] public noncomputable section
namespace OrbitProof

open Matrix Finset Filter Real Products

variable {I J F T : Type} [Fintype I] [Fintype J] [DecidableEq I]
    [Field F] [Field T] {χ : F →+* T} {ρ : ℂ →+* T} {e : F →+* ℂ}

theorem params {X : Matrix I J F} (hw : WeightBound e χ ρ) (hr : AllRanks χ ρ X)
    (hx : ∀ i j, (e (X i j)).im = 0) : ParameterBound e X := by
  classical
  intro H fH Y b hy hb S hS τ ε hτ hτ' hε
  by_contra! hbad
  choose q h p hq hh hv using fun n : ℕ ↦ hbad ((n : ℝ) + 1) (by simp)
  have hA : Tendsto (fun n ↦ vecHeight (q n)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_add_of_nonneg_right zero_le_one).trans (hq n))
      tendsto_natCast_atTop_atTop
  let δ := min ε 1 / 2
  let d := max (Fintype.card I : ℝ) 1
  let r := δ / d
  have hd : 1 ≤ d := le_max_right _ _
  have hd' := zero_lt_one.trans_le hd
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := by unfold δ; linarith [min_le_right ε 1]
  have hεδ : 2 * δ ≤ ε := by unfold δ; linarith [min_le_left ε 1]
  have hr' : 0 < r := div_pos hδ hd'
  have hr'' : r ≤ 1 := (div_le_one hd').mpr (hδ'.trans hd)
  have hrd : r * (Fintype.card I : ℝ) ≤ δ := by
    refine (mul_le_mul_of_nonneg_left (le_max_left _ 1) hr'.le).trans ?_
    exact (div_mul_cancel₀ δ hd'.ne').le
  let E n := residual e X Y b (q n) (h n) (p n)
  have hf : ∃ᶠ n in atTop, ∃ s : Finset I, ∀ i, i ∈ s ↔ E n i < vecHeight (q n) ^ (1-r) :=
    Frequently.of_forall fun n ↦
      ⟨univ.filter (fun i ↦ E n i < vecHeight (q n) ^ (1-r)),by simp⟩
  obtain ⟨s,hs⟩ := frequently_exists.mp hf
  obtain ⟨φ,hφ,hf'⟩ := extraction_of_frequently_atTop hs
  have hq' (n) : 1 ≤ vecHeight (q n) := (le_add_of_nonneg_left (Nat.cast_nonneg n)).trans (hq n)
  have hout {D : Type} [Fintype D] (v : D → ℤ) : 1 ≤ ∏ j, out S (v j) :=
    one_le_prod₀ fun j _ ↦ out_ge_one _ _
  have hh' (n) := Products.truncate (E := E (φ n)) (V := fun i ↦ out S (p (φ n) i))
    (hq' (φ n)) (one_le_mul_of_one_le_of_one_le (hout (q (φ n))) (hout (h (φ n))))
    (fun i ↦ abs_nonneg _) (fun i ↦ out_ge_one _ _) hδ hεδ hr' hrd (hv (φ n)) s (hf' n)
  have : Nonempty s := (hh' 0).1.to_subtype
  apply retained (X := X.submatrix (fun i : s ↦ i.val) id)
    (Y := Y.submatrix (fun i : s ↦ i.val) id) (b := fun i : s ↦ b i)
    (fun i ↦ hx i) (fun i ↦ hy i) (fun i ↦ hb i) (hr.2 s) hw hS hτ hτ' hδ hδ' hr' hr''
    (q ∘ φ) (h ∘ φ) (fun n (i : s) ↦ p (φ n) i)
    (hA.comp hφ.tendsto_atTop) (fun n ↦ hq' (φ n)) (fun n ↦ hh (φ n))
    (fun n i ↦ (hf' n i).mp i.property) (fun n ↦ (hh' n).2)

end OrbitProof
