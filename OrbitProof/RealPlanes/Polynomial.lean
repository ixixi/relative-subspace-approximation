module

public import OrbitProof.RealPlanes.Germ
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.Sequences

/-!
# Polynomial representatives

Evaluation at any sequence commutes with passage to germs, and at fixed
real arguments the values converge to those of the original polynomial.
-/

public noncomputable section

namespace OrbitProof.RealDescent

open Filter Topology Polynomial

variable {K L : Subfield ℝ} {σ : L →+* SeqRing ℝ}

theorem polynomials (hσ : ∀ z : L, Tracks K z (σ z)) (p : L[X]) :
    ∃ q : ℕ → (algebraicClosure K ℝ)[X],
      (∀ t : ℝ, Tendsto (fun n => aeval t (q n)) atTop (𝓝 (aeval t p))) ∧
      (∀ y : ℕ → ℝ, (↑(fun n => aeval (y n) (q n)) : SeqRing ℝ) = eval₂ σ (↑y : SeqRing ℝ) p) := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    obtain ⟨q, hq, eq⟩ := hp
    obtain ⟨s, hs, es⟩ := hr
    refine ⟨q + s, fun t => ?_, fun y => ?_⟩
    · simp only [Pi.add_apply, map_add]
      exact (hq t).add (hs t)
    · simp only [Pi.add_apply, map_add, eval₂_add, ← eq y, ← es y]
      rfl
  | monomial d a =>
    obtain ⟨f, he, hf⟩ := hσ a
    refine ⟨fun n => monomial d (f n), fun t => ?_, fun y => ?_⟩
    · simp only [aeval_monomial]
      exact hf.mul tendsto_const_nhds
    · simp only [aeval_monomial, eval₂_monomial, ← he]
      rfl

theorem tracks_of_eventually {y : ℕ → ℝ} {x : ℝ}
    (hy : Tendsto y atTop (𝓝 x)) (ha : ∀ᶠ n in atTop, y n ∈ algebraicClosure K ℝ) :
    Tracks K x (↑y : SeqRing ℝ) := by
  classical
  let f (n : ℕ) : algebraicClosure K ℝ :=
    if h : y n ∈ algebraicClosure K ℝ then ⟨y n, h⟩ else 0
  have he : (fun n => (f n : ℝ)) =ᶠ[atTop] y := by
    filter_upwards [ha] with n hn
    simp only [f, dite_eq_left hn]
  exact ⟨f, Germ.coe_eq.mpr he, hy.congr' he.symm⟩

theorem tracks_rat (K : Subfield ℝ) (x : ℝ) : ∃ u, Tracks K x u := by
  obtain ⟨f, hf, ht⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast x)
  refine ⟨_, tracks_of_eventually ht (Eventually.of_forall fun n => ?_)⟩
  obtain ⟨r, hr⟩ := hf n
  rw [← hr]
  simp

theorem algebraic_root {q : (algebraicClosure K ℝ)[X]} {z : ℝ}
    (hne : q.map (algebraMap (algebraicClosure K ℝ) ℝ) ≠ 0)
    (hz : (q.map (algebraMap (algebraicClosure K ℝ) ℝ)).eval z = 0) :
    z ∈ algebraicClosure K ℝ := by
  rw [eval_map] at hz
  have ha : IsAlgebraic (algebraicClosure K ℝ) z :=
    ⟨q, fun e => hne (by rw [e, Polynomial.map_zero]), hz⟩
  exact mem_algebraicClosure_iff.mpr (isIntegral_trans z ha.isIntegral).isAlgebraic

end OrbitProof.RealDescent
