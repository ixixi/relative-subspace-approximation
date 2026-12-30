module

public import OrbitProof.Examples.PowerData

/-! The exact supremum of the ordinary polynomial approximation exponents. -/

@[expose] public noncomputable section

namespace OrbitProof.Approx

open Filter Polynomial

def Exponents (x : ℝ) (d : ℕ) : Set ℝ :=
  {w | ∀ B : ℝ, ∃ P : ℤ[X], P.natDegree ≤ d ∧ B ≤ polyHeight P ∧
    0 < |aeval x P| ∧ |aeval x P| ≤ polyHeight P ^ (-w)}

def powerExponent (x : ℝ) (d : ℕ) : ℝ := sSup (Exponents x d)

variable {x w : ℝ} {d : ℕ}

theorem exponent_lower (hd : 0 < d) (hx : Nonresonant (powerMatrix x d))
    (hw : w < d) : w ∈ Exponents x d := by
  let K := numeratorCost (powerMatrix x d)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr hw))) (K ^ d))
  intro B
  obtain ⟨q,p,hq,hB,he,hprod⟩ := dirichlet hx hd (max T B)
  have hHp : vecHeight q ≤ polyHeight (encode q p) := by rw [encode_height]; exact le_max_left _ _
  have hH := zero_lt_one.trans_le ((height_pos hq).trans hHp)
  obtain ⟨i,hi⟩ := hx q p hq
  rw [show i = 0 from Subsingleton.elim _ _] at hi
  refine ⟨encode q p, encode_degree _ _, ((le_max_right _ _).trans hB).trans hHp, ?_, ?_⟩
  · rw [encode_eval]; exact abs_pos.mpr hi
  rw [encode_eval, Real.rpow_neg hH.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hH _)]
  have hctl : polyHeight (encode q p) ≤ K * vecHeight q := height_control hq (he 0)
  have hsmall : polyHeight (encode q p) ^ w ≤ vecHeight q ^ d := by
    have hpow := hT _ (((le_max_left _ _).trans hB).trans hHp)
    have hk : 0 < K := cost_pos _
    apply le_of_mul_le_mul_left _ (pow_pos hk d)
    calc
      _ ≤ polyHeight (encode q p) ^ ((d : ℝ) - w) * polyHeight (encode q p) ^ w :=
        mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hH.le w)
      _ = polyHeight (encode q p) ^ d := by
        rw [← Real.rpow_add hH, sub_add_cancel, Real.rpow_natCast]
      _ ≤ _ := by rw [← mul_pow]; exact pow_le_pow_left₀ hH.le hctl d
  rw [Fin.prod_univ_one] at hprod
  exact (mul_le_mul_of_nonneg_left hsmall (abs_nonneg _)).trans hprod

theorem polynomial_lower (hd : 0 < d) (hx : Lower (powerMatrix x d))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 1 < T ∧ ∀ P : ℤ[X], P.natDegree ≤ d → T ≤ polyHeight P →
      polyHeight P ^ (-((d : ℝ) + ε)) ≤ |aeval x P| := by
  obtain ⟨B,hB⟩ := hx ε hε
  let K := numeratorCost (powerMatrix x d)
  let T := max 2 (K * B)
  have hT : 1 < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨T, hT, ?_⟩
  intro P hP hH
  obtain ⟨q,p,rfl⟩ := exists_encoding _ hP
  rw [encode_eval]
  let H := polyHeight (encode q p)
  have hH1 : 1 < H := hT.trans_le hH
  have hH0 := zero_lt_one.trans hH1
  by_cases he : |error (powerMatrix x d) q p 0| ≤ 1
  · have hq : q ≠ 0 := by
      intro h
      subst q
      simp [H, encode_height, vecHeight] at hH1
      simp [error] at he
      exact hH1.not_ge he
    have hq1 := height_pos hq
    have hq0 := zero_lt_one.trans_le hq1
    have hHp : vecHeight q ≤ H := by unfold H; rw [encode_height]; exact le_max_left _ _
    have hHB : B ≤ vecHeight q :=
      le_of_mul_le_mul_left (((le_max_right _ _).trans hH).trans (height_control hq he))
        (cost_pos (powerMatrix x d))
    have hn : out ∅ (p 0) ≤ H := by
      rw [out_empty]
      exact max_le hH1.le (by unfold H; rw [encode_height]; exact le_max_right _ _)
    have hmain := hB q p hHB
    rw [Fin.prod_univ_one, Fin.prod_univ_one, Nat.cast_one] at hmain
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    calc
      _ = H ^ (1 - ε - (d : ℝ)) / H := by
        rw [show -((d : ℝ)+ε) = 1-ε-d-1 by ring, Real.rpow_sub hH0, Real.rpow_one]
      _ ≤ vecHeight q ^ (1 - ε - (d : ℝ)) / H :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hq0 hHp (by linarith)) hH0.le
      _ = vecHeight q ^ (1 - ε) / (vecHeight q ^ d * H) := by
        rw [Real.rpow_sub hq0 (1-ε), Real.rpow_natCast, div_div]
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity), mul_comm]
        exact hmain.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (denominator_product q hq) hn (out_empty_pos _).le (by positivity))
          (abs_nonneg _))
  exact (Real.rpow_le_one_of_one_le_of_nonpos hH1.le (by linarith [Nat.cast_nonneg (α := ℝ) d]))
    |>.trans (le_of_not_ge he)

theorem power_of_lower (hd : 0 < d) (hx : Lower (powerMatrix x d)) :
    powerExponent x d = d := by
  have hlow := fun w (hw : w < (d : ℝ)) => exponent_lower hd (hx.nonresonant (by decide)) hw
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, hlow _ (sub_lt_self _ zero_lt_one)⟩
    ?_ (fun w hw => ⟨(w + d)/2, hlow _ (by linarith), by linarith⟩)
  intro w hw
  by_contra! h
  obtain ⟨T,hT,ht⟩ := polynomial_lower hd hx (show 0 < (w - d)/2 by linarith)
  obtain ⟨P,hP,hH,_,he⟩ := hw T
  exact (Real.rpow_lt_rpow_of_exponent_lt (hT.trans_le hH)
    (show -w < -((d : ℝ) + (w - d)/2) by linarith)).not_ge ((ht _ hP hH).trans he)

end OrbitProof.Approx
