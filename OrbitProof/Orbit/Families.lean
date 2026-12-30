module

public import OrbitProof.Orbit.Joint

/-! Exact approximations of algebraic constants and arbitrary finite families. -/

public section

namespace OrbitProof

open MvPolynomial Filter NumberField IntermediateField

variable {ι κ : Type} {u : ι → ℂ} {x : ℂ}

/-- Taking components requires no change to the parameters. -/
theorem Admissible.comp (h : Admissible u) (f : κ → ι) : Admissible (u ∘ f) := by
  obtain ⟨F, hn, hg, m, hm, Y, hY, D, C, hc, h⟩ := h
  refine ⟨F, hn, hg, m, hm, Y, hY, D, C, hc, fun σ hs hs' A hA => ?_⟩
  obtain ⟨Z, T, hZ, hT, U, P, t, y, z, hb, hz, ha⟩ := h σ hs hs' A hA
  refine ⟨Z, T, hZ, hT, U, fun j => ⟨(P j).den, (P j).num ∘ f⟩, t, y, z,
    fun j => ⟨(hb j).1, fun i => (hb j).2 (f i)⟩, hz, ?_⟩
  filter_upwards [ha] with i hi
  exact ⟨hi.1, hi.2.1, fun j => hi.2.2 (f j)⟩

theorem IsOrbit.of_mem {F : IntermediateField ℚ ℂ} [NumberField F] [IsGalois ℚ F]
    (h : x ∈ F) : IsOrbit x := by
  refine ⟨F, inferInstance, inferInstance, 1, by decide, Empty, inferInstance, 0, 1,
    one_pos, fun σ hs hs' A hA => ?_⟩
  refine ⟨Empty, Unit, inferInstance, inferInstance, 0,
    fun _ => ⟨1, fun _ => C (⟨x, h⟩ : F)⟩, fun _ => (), fun _ => Empty.elim, fun _ => Empty.elim,
    fun _ => ⟨BiBound.one, fun _ => BiBound.const _⟩, fun j => j.elim, ?_⟩
  exact .of_forall fun i => ⟨fun j => j.elim, by simp [Formula.Approx, (Real.exp_pos _).le]⟩

theorem IsOrbit.algebraic (h : x ∈ k) : IsOrbit x := by
  let p := minpoly ℚ x
  let F := IntermediateField.adjoin ℚ (p.rootSet ℂ)
  have : Polynomial.IsSplittingField ℚ F p :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have := Polynomial.IsSplittingField.finiteDimensional F p
  have := Normal.of_isSplittingField (E := F) p
  have : NumberField F := {}
  have : IsGalois ℚ F := {}
  apply IsOrbit.of_mem (F := F)
  exact IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.mpr
    ⟨minpoly.ne_zero (mem_algebraicClosure_iff.mp h).isIntegral, minpoly.aeval ℚ x⟩)

theorem admissible_iff [Finite ι] : Admissible u ↔ ∀ i, IsOrbit (u i) := by
  refine ⟨fun h i => h.comp (fun _ : Unit => i), ?_⟩
  revert u
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro u hu
    have h := (ih (u := u ∘ e) (fun i => hu (e i))).comp e.symm
    simpa [Function.comp_def] using h
  | h_empty =>
    intro u _
    have h : Admissible (fun _ : Unit => (0 : ℂ)) := IsOrbit.algebraic (zero_mem _)
    convert h.comp (fun _ : PEmpty => ()) using 1
    funext i
    exact i.elim
  | h_option ih =>
    intro u hu
    have h := (ih (u := u ∘ some) (fun i => hu (some i))).joint (hu none)
    convert h.comp (fun j => Option.elim j (Sum.inr ()) Sum.inl) using 1
    funext j
    cases j <;> rfl

end OrbitProof
