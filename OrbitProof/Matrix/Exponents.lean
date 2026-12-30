module

public import OrbitProof.Estimates.Outside

/-! Exponents on a single vector. A zero error receives the cap directly.
The logarithm of an error product is used only on the uncapped branch. -/

@[expose] public noncomputable section
namespace OrbitProof.Products

open Filter Finset Real
open scoped Topology

variable {D I : Type} [Fintype D] [Fintype I]

def capped (A cap x : ℝ) : ℝ := if x = 0 then cap else min cap (1 - log x / log A)

theorem capped_bounds {A cap x ρ : ℝ} (hA : 1 < A) (hc : ρ ≤ cap)
    (hx : 0 ≤ x) (he : x ≤ A ^ (1-ρ)) :
    ρ ≤ capped A cap x ∧ capped A cap x ≤ cap ∧ x ≤ A ^ (1-capped A cap x) := by
  have h := zero_lt_one.trans hA
  unfold capped
  split
  · next hz => exact ⟨hc,le_rfl, hz.le.trans (rpow_nonneg h.le _)⟩
  · next hz =>
    have hx' := hx.lt_of_ne (Ne.symm hz)
    have hl := log_le_log hx' he
    rw [log_rpow h] at hl
    have hr := (div_le_iff₀ (log_pos hA)).mpr hl
    refine ⟨le_min hc (by linarith),min_le_left _ _,?_⟩
    rw [← log_le_log_iff hx' (rpow_pos_of_pos h _), log_rpow h, ← div_le_iff₀ (log_pos hA)]
    linarith [min_le_right cap (1 - log x / log A)]

theorem vector_bounds {a : D → ℤ} (S : Finset ℕ) (hA : 1 < vecHeight a) (j : D) :
    let A := vecHeight a
    |(a j : ℝ) / A| ≤ 1 ∧
    log ‖a j‖ / log A ∈ Set.Icc (0 : ℝ) 1 ∧
    log (out S (a j)) / log A ∈ Set.Icc (0 : ℝ) 1 := by
  have h := zero_lt_one.trans hA
  have hl := log_pos hA
  have h₀ := norm_le_vecHeight a j
  have ho := out_ge_one S (a j)
  have hb : out S (a j) ≤ vecHeight a := by
    by_cases hz : a j = 0
    · simpa [hz,out] using hA.le
    exact (out_le _ hz).trans h₀
  refine ⟨?_,?_,div_nonneg (log_nonneg ho) hl.le, ?_⟩
  · rw [abs_div, abs_of_pos h, div_le_one h]
    simpa [Int.norm_eq_abs] using h₀
  · by_cases hz : a j = 0
    · simp [hz]
    have hn := ho.trans (out_le _ hz)
    exact ⟨div_nonneg (log_nonneg hn) hl.le, (div_le_one hl).mpr
      (log_le_log (zero_lt_one.trans_le hn) h₀)⟩
  · exact (div_le_one hl).mpr (log_le_log (zero_lt_one.trans_le ho) hb)

theorem excess {A δ ρ k : ℝ} {E : I → ℝ} {a : D → ℤ}
    (S : Finset ℕ) (P : Finset D) (hA : A = vecHeight a) (ha : 1 < A)
    (hk : k ≤ ρ) (hρ : ρ ≤ 1) (hδ : δ ≤ 1) (hE : ∀ i, 0 ≤ E i)
    (he : ∀ i, E i ≤ A ^ (1-ρ))
    (hv : (∏ j ∈ P, out S (a j)) * (∏ i, E i) <
      A ^ ((Fintype.card I : ℝ) * (1-k) - δ)) :
    let cap := (Fintype.card D : ℝ) + 2
    (∑ j ∈ P, log (out S (a j)) / log A) + δ ≤ ∑ i, (capped A cap (E i) - k) := by
  classical
  let cap := (Fintype.card D : ℝ) + 2
  have hc : ρ ≤ cap := hρ.trans (by unfold cap; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card D)])
  by_cases h : ∃ i, capped A cap (E i) = cap
  · obtain ⟨i,hi⟩ := h
    have h₁ : (∑ j ∈ P, log (out S (a j)) / log A) ≤ (Fintype.card D : ℝ) := by
      subst A
      calc
        _ ≤ ∑ _j ∈ P, (1 : ℝ) := sum_le_sum fun j _ ↦ (vector_bounds S ha j).2.2.2
        _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr (card_le_univ P)
    have h₂ : cap - k ≤ ∑ i, (capped A cap (E i) - k) := by
      have h' := single_le_sum (s := univ) (f := fun i ↦ capped A cap (E i)-k)
        (fun i _ ↦ sub_nonneg.mpr (hk.trans (capped_bounds ha hc (hE i) (he i)).1)) (mem_univ i)
      rwa [hi] at h'
    exact le_trans (by unfold cap; linarith) h₂
  have hu (i) : E i ≠ 0 := by
    intro hz
    exact h ⟨i, by simp [capped,hz]⟩
  have hcap (i) : capped A cap (E i) = 1 - log (E i) / log A := by
    rw [capped, ite_eq_right (hu i)]
    apply min_eq_right
    by_contra! h'
    exact h ⟨i, by rw [capped, ite_eq_right (hu i), min_eq_left h'.le]⟩
  have ho (j) : 0 < out S (a j) := zero_lt_one.trans_le (out_ge_one _ _)
  have hu' (i) := (hE i).lt_of_ne (Ne.symm (hu i))
  have hlog := log_le_log (mul_pos (prod_pos (fun j _ ↦ ho j)) (prod_pos (fun i _ ↦ hu' i))) hv.le
  rw [log_mul (prod_pos (fun j _ ↦ ho j)).ne' (prod_pos (fun i _ ↦ hu' i)).ne',
    log_prod (fun j _ ↦ (ho j).ne'), log_prod (fun i _ ↦ hu i),
    log_rpow (zero_lt_one.trans ha), ← div_le_iff₀ (log_pos ha), add_div] at hlog
  change _ ≤ ∑ i, (capped A cap (E i) - k)
  simp_rw [hcap]
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ,
    nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_div, ← Finset.sum_div]
  linarith

end OrbitProof.Products
