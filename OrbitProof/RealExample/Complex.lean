module

public import OrbitProof.RealExample.Minors
public import OrbitProof.Algebra.MatrixSpec

/-! A plane defined over the algebraic numbers on which the complex test fails. -/

@[expose] public noncomputable section

namespace OrbitProof.RealExample

open Matrix

/-- The two columns are `(u,0)` and `(0,u)` with `u = (1,-i)`. -/
def counterplane {F : Type} [Field F] (i : F) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) F :=
  fromRows !![1, 0; -i, 0] !![0, 1; 0, -i]

theorem counterplane_independent {F : Type} [Field F] (i : F) :
    LinearIndependent F (counterplane i).col := by
  apply indep_of_minor (f := ![Sum.inl 0, Sum.inr 0])
  rw [det_fin_two]
  simp [counterplane]

/-- The images are `(x+i x²)u` and `-u`. -/
theorem counterplane_image {F K T : Type} [Field F] [Field K] [Field T]
    (χ : F →+* T) (ρ : K →+* T) (x : F) {i : K} (hi : ρ i ^ 2 = -1) :
    (fromCols (twist x) (-1 : Matrix (Fin 2) (Fin 2) F)).map χ * (counterplane i).map ρ =
      !![χ x + ρ i * χ x ^ 2, -1; -(ρ i) * (χ x + ρ i * χ x ^ 2), ρ i] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [twist, counterplane, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, one_apply]
  all_goals ring_nf
  all_goals rw [hi]; ring

/-- The witness already has algebraic entries. -/
theorem algebraic_counterexample {Ω : IntermediateField k ℂ} (x : composite Ω) :
    ∃ C : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) k, LinearIndependent k C.col ∧
      ((errorMatrix (twist x)).map (fun y => (y : ℂ)) * C.map (fun y => (y : ℂ))).det = 0 := by
  let i : k := ⟨Complex.I, mem_algebraicClosure_iff'.mpr (Complex.isIntegral_I ℚ)⟩
  refine ⟨_, counterplane_independent i, ?_⟩
  have he := counterplane_image (composite Ω).val.toRingHom k.val.toRingHom x
    (i := i) Complex.I_sq
  refine (congrArg Matrix.det he).trans ?_
  simp [det_fin_two]
  ring

theorem complex_failure {Ω : IntermediateField k ℂ} (x : composite Ω) :
    ¬ R0 (twist x) := by
  obtain ⟨C, hi, he⟩ := algebraic_counterexample x
  let e := (algebraMap orbitField orbitClosure).comp (algebraMap k orbitField)
  exact fun h => h _ (Products.col_map e hi) he

end OrbitProof.RealExample
