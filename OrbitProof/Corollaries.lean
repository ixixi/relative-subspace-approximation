module

public import OrbitProof.Examples.Applications
public import OrbitProof.OptimalFamily.Final
public import OrbitProof.RealPlanes.Final

/-! The polynomial exponent in the introduction and the two conclusions for
a matrix split into main and auxiliary columns. -/

public section

namespace OrbitProof

/-- Every positive degree bound at the explicit argument has the exact exponent. -/
theorem explicit_power {d : ℕ} (hd : 0 < d) :
    Approx.powerExponent (Real.pi + ∑' j : ℕ, ((10 : ℝ) ^ (Nat.factorial (j + 1)))⁻¹) d = d :=
  power_approximation periodST explicit_mem explicit_outside hd

variable {Ω : IntermediateField k ℂ} {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {X : Matrix I J (composite Ω)}

theorem R0Real.nearest (hΩ : ST Ω) (hr : R0Real X) (hx : ∀ i j, (X i j : ℂ).im = 0) :
    NearestBound (composite Ω).val.toRingHom X :=
  (hr.nearestShift hΩ hx).zero

theorem R0Real.rows (hΩ : Ω.LinearDisjoint orbitField) (hr : R0Real X) (s : Finset I) :
    R0Real (X.submatrix (fun i : s => i.val) id) :=
  ((hr.fr hΩ).rows s).r0Real

theorem R0Real.columns {D : Type} [Fintype D] (hΩ : Ω.LinearDisjoint orbitField)
    (hr : R0Real X) (e : D → J) (he : Function.Injective e) :
    R0Real (X.submatrix id e) :=
  ((hr.fr hΩ).columns e he).r0Real

/-- The numerical real test on the enlarged matrix gives the main block's
uniform bound and simultaneous sharpness for the chosen two blocks. -/
theorem R0Real.simultaneous {n m k₀ : ℕ}
    {A : Matrix (Fin n) (Fin m ⊕ Fin k₀) (composite Ω)}
    (hΩ : ST Ω) (hr : R0Real A) (ha : ∀ i j, (A i j : ℂ).im = 0)
    (hm : 0 < m) (hn : 0 < n) :
    ParameterBound (composite Ω).val.toRingHom (A.submatrix id Sum.inl) ∧
      ∀ (α : Fin k₀ → ℝ) (v : Fin n → ℝ), (∀ j, 0 < α j ∧ α j < 1) →
        (∀ i, 0 ≤ v i) → (∑ i, v i = m + ∑ j, α j) →
        Simultaneous.Optimal (A.map fun z => (z : ℂ).re) α v :=
  ⟨(hr.columns (separation hΩ) _ Sum.inl_injective).parameters hΩ
      (fun i j => ha i (.inl j)),
    (hr.fr (separation hΩ)).simultaneousOptimal hΩ ha hm hn⟩

end OrbitProof
