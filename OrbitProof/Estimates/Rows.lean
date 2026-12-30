module

public import OrbitProof.Algebra.Sharp
public import OrbitProof.Estimates.Clear
public import OrbitProof.Estimates.Rate
public import OrbitProof.Pivot.Tensor

/-! # Simultaneous representations before selecting any row basis -/

@[expose] public noncomputable section
namespace OrbitProof

open Matrix
open scoped TensorProduct Classical

variable {Ω : IntermediateField k ℂ} {I D A R : Type} [Fintype A]

def ClearedRows (L : Matrix I D (composite Ω)) (d : composite Ω)
    (c : I → D → A → Ω) (u : A → orbitField) : Prop :=
  d ≠ 0 ∧ ∀ i j, ∑ a, coeLeft (c i j a) * algebraMap orbitField (composite Ω) (u a) =
    d * L i j

def rowTensors (c : I → D → A → Ω) (u : A → orbitField) : Matrix I D (Ω ⊗[k] ℂ) :=
  Matrix.of fun i j => ∑ a, c i j a ⊗ₜ[k] (u a : ℂ)

theorem clearRows [Fintype I] [Fintype D] (h : Ω.LinearDisjoint orbitField)
    (L : Matrix I D (composite Ω)) :
    ∃ (d : composite Ω) (A : Type) (_ : Fintype A) (c : I → D → A → Ω) (u : A → orbitField),
      ClearedRows L d c u := by
  obtain ⟨d, hd, A, _, c, u, he⟩ :=
    clearCoefficients h (fun i : I × D => L i.1 i.2)
  exact ⟨d, A, inferInstance, fun i j => c (i,j), u, hd, fun i j => he (i,j)⟩

namespace ClearedRows

variable {L : Matrix I D (composite Ω)} {d : composite Ω}
    {c : I → D → A → Ω} {u : A → orbitField}

theorem select (h : ClearedRows L d c u) (f : R → I) :
    ClearedRows (L.submatrix f id) d (c ∘ f) u :=
  ⟨h.1, fun i j => h.2 (f i) j⟩

theorem complex (h : ClearedRows L d c u) (i : I) (j : D) :
    ∑ a, (c i j a : ℂ) * (u a : ℂ) = (d : ℂ) * (L i j : ℂ) := by
  have he := congrArg (composite Ω).val.toRingHom (h.2 i j)
  rw [map_sum] at he
  exact he

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 700000 in
theorem tensor (h : ClearedRows L d c u) (hs : Ω.LinearDisjoint orbitField) (i : I) (j : D) :
    algebraMap (Ω ⊗[k] ℂ) (FormalField Ω) (rowTensors c u i j) =
    sharp hs d * sharp hs (L i j) := by
  rw [← map_mul, ← h.2 i j, rowTensors, of_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul, coeLeft, sharp_left, sharp_right]
  change _ = _ * algebraMap (Ω ⊗[k] ℂ) (FormalField Ω) ((1 : Ω) ⊗ₜ[k] (u a : ℂ))
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 700000 in
theorem determinant [Fintype I] [Fintype D] [DecidableEq I] (h : ClearedRows L d c u)
    (hs : Ω.LinearDisjoint orbitField) (C : Matrix D I ℝ)
    (hdet : (L.map (sharp hs) * C.map (fun x => rightScalar Ω (x : ℂ))).det ≠ 0) :
    (rowTensors c u * rightMatrix k Ω (C.map Complex.ofReal)).det ≠ 0 := by
  let ι := algebraMap (Ω ⊗[k] ℂ) (FormalField Ω)
  have he : (rowTensors c u).map ι = sharp hs d • L.map (sharp hs) := by
    ext i j; exact h.tensor hs i j
  have hf : (rightMatrix k Ω (C.map Complex.ofReal)).map ι =
      C.map (fun x => rightScalar Ω (x : ℂ)) := rfl
  intro hz
  have hz' := congrArg ι hz
  rw [map_zero, RingHom.map_det] at hz'
  change ((rowTensors c u * rightMatrix k Ω (C.map Complex.ofReal)).map ι).det = 0 at hz'
  rw [Matrix.map_mul, he, hf, Matrix.smul_mul, det_smul] at hz'
  exact mul_ne_zero (pow_ne_zero _ ((map_ne_zero_iff _ (sharp hs).injective).mpr h.1)) hdet hz'

end ClearedRows
end OrbitProof
