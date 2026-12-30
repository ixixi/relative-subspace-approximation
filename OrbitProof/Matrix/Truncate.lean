module

public import OrbitProof.Matrix.Exponents

/-! Removing rows with a large error. No upper bound on the numerators is used. -/

@[expose] public noncomputable section
namespace OrbitProof.Products

open Finset Real

variable {I : Type} [Fintype I] [DecidableEq I]

theorem truncate {H P ε δ ρ : ℝ} {E V : I → ℝ}
    (hH : 1 ≤ H) (hP : 1 ≤ P) (hE : ∀ i, 0 ≤ E i) (hV : ∀ i, 1 ≤ V i)
    (hδ : 0 < δ) (hε : 2*δ ≤ ε) (hρ : 0 < ρ) (hρ' : ρ * (Fintype.card I : ℝ) ≤ δ)
    (hv : P * (∏ i, V i) * (∏ i, E i) < H ^ ((Fintype.card I : ℝ)-ε))
    (s : Finset I) (hs : ∀ i, i ∈ s ↔ E i < H ^ (1-ρ)) :
    s.Nonempty ∧ P * (∏ i : s, V i) * (∏ i : s, E i) < H ^ ((Fintype.card s : ℝ)-δ) := by
  have hh := zero_lt_one.trans_le hH
  have hcg : H ^ ((1-ρ)*(sᶜ.card : ℝ)) ≤ ∏ i ∈ sᶜ, V i * E i := by
    rw [rpow_mul_natCast hh.le, ← Finset.prod_const]
    refine prod_le_prod₀ (fun _ _ ↦ rpow_nonneg hh.le _) ?_
    intro i hi
    have hm := not_lt.mp (mt (hs i).mpr (mem_compl.mp hi))
    exact hm.trans (le_mul_of_one_le_left (hE i) (hV i))
  have hl : P * (∏ i ∈ s, V i * E i) < H ^ ((s.card : ℝ)-δ) := by
    apply lt_of_mul_lt_mul_right _ (rpow_nonneg hh.le ((1-ρ)*(sᶜ.card : ℝ)))
    calc
      _ ≤ P * (∏ i ∈ s, V i * E i) * ∏ i ∈ sᶜ, V i * E i := by
        exact mul_le_mul_of_nonneg_left hcg (mul_nonneg (zero_le_one.trans hP)
          (prod_nonneg fun i _ ↦ mul_nonneg (zero_le_one.trans (hV i)) (hE i)))
      _ = P * (∏ i, V i) * ∏ i, E i := by rw [mul_assoc, prod_mul_prod_compl,
        prod_mul_distrib, mul_assoc]
      _ < H ^ ((Fintype.card I : ℝ)-ε) := hv
      _ ≤ _ := by
        rw [← rpow_add hh]
        apply rpow_le_rpow_of_exponent_le hH
        have hcard : (s.card : ℝ) + sᶜ.card = Fintype.card I := by
          exact_mod_cast card_add_card_compl s
        have hρ'' := (mul_le_mul_of_nonneg_left
          (show (sᶜ.card : ℝ) ≤ Fintype.card I by exact_mod_cast card_le_univ sᶜ) hρ.le).trans hρ'
        linarith
  constructor
  · by_contra! h
    have h' := rpow_le_one_of_one_le_of_nonpos hH (neg_nonpos.mpr hδ.le)
    simp [h] at hl
    exact hl.not_ge (h'.trans hP)
  · rw [prod_mul_distrib, ← mul_assoc] at hl
    rw [Fintype.card_coe]
    exact (show (∏ i : s, V i) = ∏ i ∈ s, V i from prod_attach s V) ▸
      (show (∏ i : s, E i) = ∏ i ∈ s, E i from prod_attach s E) ▸ hl

end OrbitProof.Products
