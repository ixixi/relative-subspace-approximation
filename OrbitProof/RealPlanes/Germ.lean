module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Field

/-!
# Limits of algebraic sequences

Nonzero limiting values give units in the ring of germs at infinity.
-/

@[expose] public noncomputable section

namespace OrbitProof.RealDescent

open Filter Topology

abbrev SeqRing (R : Type) := Germ (atTop : Filter ℕ) R

def constant (R : Type) [CommRing R] : R →+* SeqRing R where
  toFun := Germ.const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def Tracks (K : Subfield ℝ) (x : ℝ) (u : SeqRing ℝ) : Prop :=
  ∃ f : ℕ → algebraicClosure K ℝ,
    (↑(fun n => (f n : ℝ)) : SeqRing ℝ) = u ∧
    Tendsto (fun n => (f n : ℝ)) atTop (𝓝 x)

variable {K : Subfield ℝ} {x y : ℝ} {u v : SeqRing ℝ}

theorem tracks_const (z : K) : Tracks K (z : ℝ) (constant ℝ z) :=
  ⟨fun _ => algebraMap K (algebraicClosure K ℝ) z, rfl, tendsto_const_nhds⟩

theorem Tracks.add (hu : Tracks K x u) (hv : Tracks K y v) : Tracks K (x+y) (u+v) := by
  obtain ⟨f, rfl, hf⟩ := hu
  obtain ⟨g, rfl, hg⟩ := hv
  exact ⟨f + g, rfl, hf.add hg⟩

theorem Tracks.mul (hu : Tracks K x u) (hv : Tracks K y v) : Tracks K (x*y) (u*v) := by
  obtain ⟨f, rfl, hf⟩ := hu
  obtain ⟨g, rfl, hg⟩ := hv
  exact ⟨f * g, rfl, hf.mul hg⟩

theorem Tracks.unit (hu : Tracks K x u) (hx : x ≠ 0) : IsUnit u := by
  obtain ⟨f, rfl, hf⟩ := hu
  refine isUnit_iff_exists_inv.mpr ⟨(↑(fun n => (f n : ℝ)⁻¹) : SeqRing ℝ), ?_⟩
  apply Germ.coe_eq.mpr
  filter_upwards [hf.eventually_ne hx] with n hn using mul_inv_cancel₀ hn

theorem Tracks.div (hu : Tracks K x u) (hv : Tracks K y v)
    (hy : y ≠ 0) {w : SeqRing ℝ} (hw : w * v = u) : Tracks K (x/y) w := by
  obtain ⟨f, rfl, hf⟩ := hu
  obtain ⟨g, rfl, hg⟩ := hv
  refine ⟨f / g, ?_, hf.div hg hy⟩
  apply (Tracks.unit (K := K) (u := (↑(fun n => (g n : ℝ)) : SeqRing ℝ))
    ⟨g, rfl, hg⟩ hy).mul_right_cancel
  rw [hw]
  apply Germ.coe_eq.mpr
  filter_upwards [hg.eventually_ne hy] with n hn using div_mul_cancel₀ _ hn

end OrbitProof.RealDescent
