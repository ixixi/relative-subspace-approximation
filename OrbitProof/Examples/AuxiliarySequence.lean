module

public import OrbitProof.Examples.BoxSequence

/-! The auxiliary exponent on arbitrary sequences from the rectangular boxes. -/

@[expose] public noncomputable section

namespace OrbitProof

open Filter Approx

variable {x : ℝ}

namespace Approx

/-- The geometric estimates hold uniformly over all differences with large height.
The same threshold works for the entire range of auxiliary exponents. -/
theorem skew_threshold (hx : Lower (powerMatrix x 2)) :
    let K := numeratorCost (powerMatrix x 2)
    ∃ T : ℝ, ∀ (L : ℝ) (q h p : ℤ),
      let H := |(q : ℝ)|
      let M := max H |(h : ℝ)|
      1 ≤ L → T ≤ M → H ≤ L ^ 3 → |(h : ℝ)| ≤ L →
      |x * q + x ^ 2 * h - p| ≤ (L ^ 4)⁻¹ →
      1 < M ∧ M ^ ((3:ℝ)/4) ≤ K * M ^ 3 * (L ^ 4)⁻¹ ∧
      L ^ ((16:ℝ)/9) ≤ K ^ ((4:ℝ)/9) * M ∧ M = H ∧ L ≤ H ^ ((2:ℝ)/3) ∧
      |(h : ℝ)| ≤ H ^ ((2:ℝ)/3) ∧
      ∀ c : ℝ, 0 ≤ c → c < 1 →
        out ∅ q * out ∅ p * out ∅ h ^ c * |x * q + x ^ 2 * h - p| ≤
          K * H ^ 2 * L ^ c * (L ^ 4)⁻¹ ∧
        K * H ^ 2 * L ^ c * (L ^ 4)⁻¹ ≤ K * H ^ (1-(1-c)/3) := by
  intro K
  have hk : 0 < K := cost_pos _
  obtain ⟨T,hT⟩ := hx (1/4) (by norm_num)
  obtain ⟨U,hU⟩ := absorb (show 0 < (8:ℝ)/3-9/4 by norm_num) K
  refine ⟨max T (max U 2),?_⟩
  intro L q h p H M hL ht hqL hh he
  obtain ⟨ht',hu,h2⟩ := (show T ≤ M ∧ U ≤ M ∧ 2 ≤ M by simpa [max_le_iff] using ht)
  have hM : 1 < M := by linarith
  have hm := zero_lt_one.trans hM
  let u : Fin 2 → ℤ := ![q,h]
  let v : Fin 1 → ℤ := ![p]
  have huM : vecHeight u = M := height_pair u
  have hq : u ≠ 0 := by
    intro e
    rw [← huM] at hM
    simp [e, vecHeight] at hM
  have he' : |error (powerMatrix x 2) u v 0| ≤ (L ^ 4)⁻¹ := by
    simpa [error, powerMatrix, Fin.sum_univ_two, u, v] using he
  have ha := hT u v (huM ▸ ht')
  rw [Fin.prod_univ_one, Fin.prod_univ_one, Nat.cast_one, huM] at ha
  have hp : out ∅ (v 0) ≤ K * M :=
    (numerator_bound hq 0 (he'.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hL)))).trans_eq
      (by rw [huM])
  have h' : M ^ ((1:ℝ)-1/4) ≤ K * M ^ 3 * (L ^ 4)⁻¹ := by
    apply ha.trans
    rw [show K * M ^ 3 = M ^ 2 * (K * M) by ring]
    have hd := denominator_product u hq
    rw [huM] at hd
    exact mul_le_mul (mul_le_mul hd hp (out_empty_pos _).le
      (pow_nonneg hm.le _)) he' (abs_nonneg _) (by positivity)
  obtain ⟨h16,h23⟩ := aspect hM hk hL h' (hU _ hu)
  have hsmall : |(h : ℝ)| < M :=
    (hh.trans h23).trans_lt (by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hM (show (2:ℝ)/3 < 1 by norm_num))
  have hmain : M = H := max_eq_left ((lt_max_iff.mp hsmall).resolve_right (lt_irrefl _)).le
  refine ⟨hM,by rwa [show (3:ℝ)/4 = 1-1/4 by norm_num],h16,hmain,?_,?_,?_⟩
  · rwa [← hmain]
  · rw [← hmain]
    exact hh.trans h23
  intro c hc0 hc
  have hh' : out ∅ h ^ c ≤ L ^ c := by
    rw [out_empty]
    exact Real.rpow_le_rpow (by positivity) (max_le hL hh) hc0
  have hq' : out ∅ q ≤ M := (denominator_bound hq 0).trans_eq huM
  rw [← hmain] at hqL ⊢
  refine ⟨?_,skew_product hk hm (zero_lt_one.trans_le hL) hqL hc⟩
  rw [show K * M ^ 2 = M * (K * M) by ring]
  exact mul_le_mul (mul_le_mul (mul_le_mul hq' hp (out_empty_pos _).le hm.le) hh'
    (Real.rpow_nonneg (out_empty_pos _).le _) (by positivity)) he (abs_nonneg _) (by positivity)

/-- Supply the whole sequence first. Height growth and the aspect ratio
hold before the exponent and its margin are chosen. -/
theorem auxiliary_along (hx : Lower (powerMatrix x 2)) {q h p : ℕ → ℤ}
    (hb : ∀ r : ℕ, let L := (r : ℝ) + 1
                   (q r,h r) ≠ (0,0) ∧ |(q r : ℝ)| ≤ L ^ 3 ∧ |(h r : ℝ)| ≤ L ∧
                   |x * q r + x ^ 2 * h r - p r| ≤ (L ^ 4)⁻¹) :
    let K := numeratorCost (powerMatrix x 2)
    let H := fun r => |(q r : ℝ)|
    let M := fun r => max (H r) |(h r : ℝ)|
    Tendsto M atTop atTop ∧ Tendsto H atTop atTop ∧
    (∀ᶠ (r : ℕ) in atTop,
      let L := (r : ℝ) + 1
      1 < M r ∧ M r ^ ((3:ℝ)/4) ≤ K * M r ^ 3 * (L ^ 4)⁻¹ ∧
      L ^ ((16:ℝ)/9) ≤ K ^ ((4:ℝ)/9) * M r ∧ M r = H r ∧ L ≤ H r ^ ((2:ℝ)/3) ∧
      |(h r : ℝ)| ≤ H r ^ ((2:ℝ)/3) ∧
      ∀ c : ℝ, 0 ≤ c → c < 1 →
        out ∅ (q r) * out ∅ (p r) * out ∅ (h r) ^ c * |x * q r + x ^ 2 * h r - p r| ≤
          K * H r ^ 2 * L ^ c * (L ^ 4)⁻¹ ∧
        K * H r ^ 2 * L ^ c * (L ^ 4)⁻¹ ≤ K * H r ^ (1-(1-c)/3)) ∧
    ∀ c ε : ℝ, 0 ≤ c → c < 1 → ε < (1-c)/3 → ∀ᶠ (r : ℕ) in atTop,
      1 < H r ∧ |(h r : ℝ)| ≤ H r ^ ((2:ℝ)/3) ∧
      out ∅ (q r) * out ∅ (p r) * out ∅ (h r) ^ c * |x * q r + x ^ 2 * h r - p r| <
        H r ^ (1-ε) := by
  intro K H M
  let u (r : ℕ) := ![q r,h r]
  let v (r : ℕ) := ![p r]
  have hu (r) : u r ≠ 0 := by
    intro e
    exact (hb r).1 (Prod.ext (congrFun e 0) (congrFun e 1))
  have he (r : ℕ) (i : Fin 1) :
      |error (powerMatrix x 2) (u r) (v r) i| ≤ (((r : ℝ) + 1) ^ 4)⁻¹ := by
    simpa [error, powerMatrix, Fin.sum_univ_two, u, v, Subsingleton.elim i 0] using (hb r).2.2.2
  have hM : Tendsto M atTop atTop :=
    (box_limit (hx.nonresonant (by decide)) (by decide : 0 < 4) hu he).congr'
      (Eventually.of_forall fun r => height_pair (u r))
  obtain ⟨T,hT⟩ := skew_threshold hx
  have ha := (hM.eventually (eventually_ge_atTop T)).mono fun r hr =>
    hT ((r : ℝ)+1) (q r) (h r) (p r) (by simp) hr (hb r).2.1 (hb r).2.2.1 (hb r).2.2.2
  have hH : Tendsto H atTop atTop := hM.congr' (ha.mono fun _ h => h.2.2.2.1)
  refine ⟨hM,hH,ha,?_⟩
  intro c ε hc0 hc hε
  obtain ⟨U,hU⟩ := absorb (sub_pos.mpr hε) K
  filter_upwards [ha,hH.eventually (eventually_ge_atTop U)] with r hr hu'
  obtain ⟨h1,_,_,hmain,_,hh,hP⟩ := hr
  have h' : 1 < H r := h1.trans_eq hmain
  have hpos := zero_lt_one.trans h'
  obtain ⟨hl,hr'⟩ := hP c hc0 hc
  refine ⟨h',hh,(hl.trans hr').trans_lt ?_⟩
  calc
    _ < H r ^ ((1-c)/3-ε) * H r ^ (1-(1-c)/3) :=
      mul_lt_mul_of_pos_right (hU _ hu') (by positivity)
    _ = H r ^ (1-ε) := by rw [← Real.rpow_add hpos]; ring_nf

theorem auxiliary_differences (x : ℝ) :
    ∃ q h p : ℕ → ℤ, ∀ r : ℕ, let L := (r : ℝ) + 1
                              (q r,h r) ≠ (0,0) ∧ |(q r : ℝ)| ≤ L ^ 3 ∧ |(h r : ℝ)| ≤ L ∧
                              |x * q r + x ^ 2 * h r - p r| ≤ (L ^ 4)⁻¹ := by
  have hc (L : ℕ) : (L ^ 4) ^ 1 < ∏ j, (![L^3,L] j + 1) := by
    rw [Fin.prod_univ_two]
    simp
    nlinarith [Nat.zero_le (L^3)]
  choose u v hu huB he using (fun a : ℕ => rectangular (powerMatrix x 2) ![(a+1)^3,a+1]
    ((a+1)^4) (by positivity) (hc (a+1)))
  refine ⟨fun r => u r 0,fun r => u r 1,fun r => v r 0,?_⟩
  intro r
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    apply hu r
    funext i
    fin_cases i
    · exact (Prod.mk.inj h).1
    · exact (Prod.mk.inj h).2
  · rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast (show (u r 0).natAbs ≤ (r+1)^3 from huB r 0)
  · rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast (show (u r 1).natAbs ≤ r+1 from huB r 1)
  · simpa [error, powerMatrix, Fin.sum_univ_two] using (he r 0).le

end Approx

/-- One sequence from boxes of side lengths L cubed and L witnesses every
decrease of the auxiliary exponent throughout the claimed range of epsilon. -/
theorem auxiliary_sequence {Ω : IntermediateField k ℂ} (hΩ : ST Ω)
    (hx : (x : ℂ) ∈ composite Ω) (hx' : (x : ℂ) ∉ orbitField) :
    ∃ q h p : ℕ → ℤ,
    (∀ r : ℕ, let L := (r : ℝ) + 1
              (q r,h r) ≠ (0,0) ∧ |(q r : ℝ)| ≤ L ^ 3 ∧ |(h r : ℝ)| ≤ L ∧
              |x * q r + x ^ 2 * h r - p r| ≤ (L ^ 4)⁻¹) ∧
    let K := numeratorCost (powerMatrix x 2)
    let H := fun r => |(q r : ℝ)|
    let M := fun r => max (H r) |(h r : ℝ)|
    Tendsto M atTop atTop ∧ Tendsto H atTop atTop ∧
    (∀ᶠ (r : ℕ) in atTop,
      let L := (r : ℝ) + 1
      1 < M r ∧ M r ^ ((3:ℝ)/4) ≤ K * M r ^ 3 * (L ^ 4)⁻¹ ∧
      L ^ ((16:ℝ)/9) ≤ K ^ ((4:ℝ)/9) * M r ∧ M r = H r ∧ L ≤ H r ^ ((2:ℝ)/3) ∧
      |(h r : ℝ)| ≤ H r ^ ((2:ℝ)/3) ∧
      ∀ c : ℝ, 0 ≤ c → c < 1 →
        out ∅ (q r) * out ∅ (p r) * out ∅ (h r) ^ c * |x * q r + x ^ 2 * h r - p r| ≤
          K * H r ^ 2 * L ^ c * (L ^ 4)⁻¹ ∧
        K * H r ^ 2 * L ^ c * (L ^ 4)⁻¹ ≤ K * H r ^ (1-(1-c)/3)) ∧
    ∀ c ε : ℝ, 0 ≤ c → c < 1 → ε < (1-c)/3 → ∀ᶠ (r : ℕ) in atTop,
      1 < H r ∧ |(h r : ℝ)| ≤ H r ^ ((2:ℝ)/3) ∧
      out ∅ (q r) * out ∅ (p r) * out ∅ (h r) ^ c * |x * q r + x ^ 2 * h r - p r| <
        H r ^ (1-ε) := by
  obtain ⟨q,h,p,hb⟩ := auxiliary_differences x
  exact ⟨q,h,p,hb,auxiliary_along (power_lower hx 2 (shift (remainders hΩ hx hx' 1 2))) hb⟩

end OrbitProof
