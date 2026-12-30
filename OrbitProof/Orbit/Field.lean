module

public import OrbitProof.Orbit.Families

/-!
# The perturbation field

For a field operation, request accuracy A+1 first. The factor exp(-N)
then absorbs any fixed loss in the norm estimates. Inversion only uses the
eventual lower bound coming from the nonzero limit.
-/

@[expose] public noncomputable section

namespace OrbitProof

open MvPolynomial Filter NumberField IntermediateField
open scoped Topology

variable {ι : Type} {u : ι → ℂ} {x y : ℂ}

/-- Reserve one unit of exponential accuracy. -/
theorem exp_reserve (A B : ℝ) :
    ∀ᶠ i : ℕ in atTop, B * Real.exp (-(A+1) * i) ≤ Real.exp (-A * i) := by
  have h : Tendsto (fun i : ℕ => B * Real.exp (-(i : ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul B
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with i hi
  rw [show -(A+1)*(i : ℝ) = -i + -A*i by ring, Real.exp_add, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hi.le

theorem exp_accuracy {A : ℝ} (hA : 0 < A) :
    Tendsto (fun i : ℕ => Real.exp (-A*i)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hA)

/-- A common observation used for the three rational operations. -/
private theorem transform (h : Admissible u) (d : ℕ → ℕ)
    (op : ∀ {F : IntermediateField ℚ ℂ} {Y Z : Type}, Formula F Y Z ι → Formula F Y Z Unit)
    (deg : ∀ {F : IntermediateField ℚ ℂ} {Y Z : Type} {P : Formula F Y Z ι} {D U : ℕ},
      P.Bounded D U → (op P).Bounded (d D) (d U))
    (err : ∀ A : ℝ, 1 ≤ A → ∀ᶠ i : ℕ in atTop, ∀ {F : IntermediateField ℚ ℂ}
      {Y Z : Type} {P : Formula F Y Z ι} {a : Y → F} {b : Z → F},
      P.Approx a b u (Real.exp (-(A+1)*i)) →
        (op P).Approx a b (fun _ => x) (Real.exp (-A*i))) : IsOrbit x := by
  obtain ⟨F, hn, hg, m, hm, Y, hY, D, C, hc, h⟩ := h
  refine ⟨F, hn, hg, m, hm, Y, hY, d D, C, hc, fun σ hs hs' A hA => ?_⟩
  obtain ⟨Z, T, hZ, hT, U, P, t, a, b, hb, hz, ha⟩ := h σ hs hs' (A+1) (by linarith)
  refine ⟨Z, T, hZ, hT, d U, fun j => op (P j), t, a, b, fun j => deg (hb j), hz, ?_⟩
  filter_upwards [ha, err A hA] with i hi he
  exact ⟨hi.1, he hi.2⟩

theorem IsOrbit.add (hx : IsOrbit x) (hy : IsOrbit y) : IsOrbit (x+y) := by
  apply transform (Admissible.joint hx hy) id
    (fun P => ⟨P.den, fun _ => P.num (.inl ()) + P.num (.inr ())⟩)
    (fun h => ⟨h.1, fun _ => (h.2 _).add (h.2 _)⟩)
  intro A _
  filter_upwards [exp_reserve A 2] with i hi F Y Z P a b h
  refine ⟨h.1, fun _ => ?_⟩
  simp only [map_add, IntermediateField.coe_add, add_div, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (h.2 (.inl ())) (h.2 (.inr ()))).trans
    (by rw [two_mul] at hi; exact hi))

private theorem norm_mul_error {a b x y : ℂ} {e : ℝ}
    (ha : ‖a-x‖ ≤ e) (hb : ‖b-y‖ ≤ e) (he : e ≤ 1) :
    ‖a*b-x*y‖ ≤ (‖x‖+1+‖y‖)*e := by
  have hA : ‖a‖ ≤ ‖x‖ + 1 := by linarith [norm_sub_norm_le a x]
  rw [show a*b-x*y = a*(b-y) + (a-x)*y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, add_mul, mul_comm ‖y‖]
  exact add_le_add (mul_le_mul hA hb (norm_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

theorem IsOrbit.mul (hx : IsOrbit x) (hy : IsOrbit y) : IsOrbit (x*y) := by
  apply transform (Admissible.joint hx hy) (fun d => d+d)
    (fun P => ⟨P.den * P.den, fun _ => P.num (.inl ()) * P.num (.inr ())⟩)
    (fun h => ⟨h.1.mul h.1, fun _ => (h.2 _).mul (h.2 _)⟩)
  intro A hA
  filter_upwards [exp_reserve A (‖x‖ + 1 + ‖y‖)] with i hi F Y Z P a b h
  have he : Real.exp (-(A+1)*i) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  refine ⟨by simpa only [map_mul] using mul_ne_zero h.1 h.1, fun _ => ?_⟩
  simp only [map_mul, IntermediateField.coe_mul, ← div_mul_div_comm]
  exact (norm_mul_error (h.2 (.inl ())) (h.2 (.inr ())) he).trans hi

private theorem norm_inv_error {a x : ℂ} {e : ℝ} (hx : x ≠ 0)
    (ha : ‖a-x‖ ≤ e) (he : e < ‖x‖/2) :
    a ≠ 0 ∧ ‖a⁻¹-x⁻¹‖ ≤ (‖x‖/2*‖x‖)⁻¹*e := by
  have hp := norm_pos_iff.mpr hx
  have hA : ‖x‖/2 ≤ ‖a‖ := by linarith [norm_sub_norm_le x a, norm_sub_rev x a]
  have h0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨h0, ?_⟩
  rw [inv_sub_inv h0 hx, norm_div, norm_mul, norm_sub_rev, inv_mul_eq_div]
  exact div_le_div₀ (le_trans (norm_nonneg _) ha) ha (by positivity)
    (mul_le_mul_of_nonneg_right hA hp.le)

theorem IsOrbit.inv (hx : IsOrbit x) : IsOrbit x⁻¹ := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  apply transform hx id (fun P => ⟨P.num (), fun _ => P.den⟩)
    (fun h => ⟨h.2 (), fun _ => h.1⟩)
  intro A hA
  have hp := norm_pos_iff.mpr h0
  filter_upwards [exp_reserve A (‖x‖/2*‖x‖)⁻¹,
    (exp_accuracy (A := A+1) (by linarith)).eventually (gt_mem_nhds (half_pos hp))]
    with i hi he F Y Z P a b h
  have hn := norm_inv_error h0 (h.2 ()) he
  refine ⟨?_, fun _ => ?_⟩
  · exact fun e => hn.1 (by simp [e])
  · simpa only [inv_div] using hn.2.trans hi

/-- E as an intermediate field over all algebraic numbers. -/
def orbitField : IntermediateField k ℂ where
  carrier := {z | IsOrbit z}
  mul_mem' := IsOrbit.mul
  add_mem' := IsOrbit.add
  inv_mem' := fun _ h => IsOrbit.inv h
  algebraMap_mem' := fun z => IsOrbit.algebraic z.property
  zero_mem' := IsOrbit.algebraic (zero_mem _)
  one_mem' := IsOrbit.algebraic (one_mem _)

theorem mem_orbitField : x ∈ orbitField ↔ IsOrbit x := Iff.rfl

theorem joint_approximation [Finite ι] (h : ∀ i, u i ∈ orbitField) : Admissible u :=
  admissible_iff.mpr h

end OrbitProof
