module

public import OrbitProof.Orbit.Factorial.Cut

/-!
# The factorial series belongs to the perturbation field

One rational truncation and at most one decimal unit suffice. Both
polynomial formulas have denominator 1 and separate degrees at most 1.
-/

@[expose] public noncomputable section

namespace OrbitProof

open Filter MvPolynomial NumberField

def factFormula (F : IntermediateField ℚ ℂ) (b : Bool) : Formula F Unit Unit Unit :=
  ⟨1, fun _ => if b then X (.inl ()) + X (.inr ()) else X (.inl ())⟩

theorem factFormula_bounded (F : IntermediateField ℚ ℂ) (b : Bool) :
    (factFormula F b).Bounded 1 1 := by
  have h : BiBound 1 1 (X (.inl ()) : MvPolynomial (Unit ⊕ Unit) F) :=
    (BiBound.left ()).mono le_rfl zero_le_one
  refine ⟨BiBound.one, fun _ => ?_⟩
  cases b
  · exact h
  · exact h.add ((BiBound.right ()).mono zero_le_one le_rfl)

theorem factApprox (F : IntermediateField ℚ ℂ) (σ A : ℝ) (hσ : 0 < σ) (hA : 1 ≤ A) :
    Approximates F 10 Unit 1 (Real.log 10) σ A (fun _ : Unit => (factorialSeries : ℂ)) := by
  let j (N : ℕ) := factCut (σ * N)
  let d (N : ℕ) := (j N + 1).factorial
  let b (N : ℕ) := decide ((d N : ℝ) ≤ (A + 2) * N)
  let u (N : ℕ) := if b N then d N else 0
  let y (N : ℕ) (_ : Unit) := (factNum (j N) : F) / factDen (j N)
  let z (N : ℕ) (_ : Unit) := (((10 : ℕ) : F)^u N)⁻¹
  have hy (N : ℕ) (i : Unit) : (y N i : ℂ) = (factSum (j N) : ℂ) := by
    simp [y, factSum]
  have hz (N : ℕ) (i : Unit) : (z N i : ℂ) = ((10 : ℂ)^u N)⁻¹ := by
    change F.val (((((10 : ℕ) : F)^u N))⁻¹) = _
    rw [map_inv₀, map_pow, map_natCast]
    norm_num
  refine ⟨Unit, Bool, inferInstance, inferInstance, 1, factFormula F, b, y, z,
    factFormula_bounded F, ?_, ?_⟩
  · intro i
    left
    refine ⟨(A + 2) * Real.log 10, .of_forall fun N => ?_⟩
    simp only [hz N i]
    refine ⟨(fact_term_aux _).1, (fact_term_aux _).2.trans ?_⟩
    rw [mul_right_comm (A + 2)]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    dsimp only [u, b]
    split
    · exact of_decide_eq_true ‹_›
    · rw [Nat.cast_zero]
      exact mul_nonneg (by linarith) (by positivity)
  · have hs := tendsto_natCast_atTop_atTop.const_mul_atTop hσ
    filter_upwards [hs.eventually_ge_atTop 1, factCut_skip hσ A, factSum_accurate A]
      with N hN hskip hacc
    refine ⟨fun i => ?_, ?_⟩
    · rw [hy N i, mul_assoc]
      exact factCut_height hN
    · have he (i : Unit) :
          ((eval (Sum.elim (y N) (z N)) ((factFormula F (b N)).num i)) : ℂ) =
            if b N then (factSum (j N + 1) : ℂ) else (factSum (j N) : ℂ) := by
        by_cases hb : b N = true
        · simp [factFormula, hb, hy, hz, u, d, factSum_succ]
        · simp [factFormula, hb, hy]
      refine ⟨by simp [factFormula], fun i => ?_⟩
      rw [he]
      simp only [factFormula, map_one, IntermediateField.coe_one, div_one]
      split
      · exact hacc (j N + 1) hskip
      · apply hacc
        exact lt_of_not_ge (fun h => ‹¬b N = true› (decide_eq_true h))

/-- The sum starts at 1!, without the term 10^(-0!). -/
theorem factorialOrbit :
    Complex.ofReal (∑' j : ℕ, ((10 : ℝ) ^ (Nat.factorial (j + 1)))⁻¹) ∈ orbitField := by
  let F : IntermediateField ℚ ℂ := ⊥
  have hF : NumberField F := {}
  exact ⟨F, hF, inferInstance, 10, by decide, Unit, inferInstance, 1,
    Real.log 10, Real.log_pos (by norm_num), fun σ hs _ A ha => factApprox F σ A hs ha⟩

end OrbitProof
