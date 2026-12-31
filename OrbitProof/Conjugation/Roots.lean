module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise convergence suffices to follow a simple real root. -/

public section

namespace OrbitProof

open Polynomial Filter Topology

/-- The quotient by the linear factor has constant nonzero sign near the root. -/
theorem simpleRoot_sign {x : ℝ} {p : ℝ[X]} (hx : p.eval x = 0)
    (hd : (derivative p).eval x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < ε ∧ p.eval (x - d) * p.eval (x + d) < 0 := by
  obtain ⟨r, hr⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from hx)
  have hn : r.eval x ≠ 0 := by
    simpa [hr, derivative_mul] using hd
  have hc : Continuous (fun t => r.eval (x - t) * r.eval (x + t)) :=
    (r.continuous.comp (continuous_const.sub continuous_id)).mul
      (r.continuous.comp (continuous_const.add continuous_id))
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < r.eval (x - t) * r.eval (x + t) :=
    hc.continuousAt.eventually (lt_mem_nhds (by simpa using mul_self_pos.mpr hn))
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hpos
  obtain ⟨d, hd₀, hd'⟩ := exists_between (lt_min hδ hε)
  have hprod := h (y := d) (by rw [Real.dist_eq, sub_zero, abs_of_pos hd₀]; exact (lt_min_iff.mp hd').1)
  refine ⟨d, hd₀, (lt_min_iff.mp hd').2, ?_⟩
  simp only [hr, eval_mul, eval_sub, eval_X, eval_C]
  calc
    _ = -(d * d) * (r.eval (x - d) * r.eval (x + d)) := by ring
    _ < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hd₀ hd₀)) hprod

theorem simpleRoot_near {x : ℝ} {p : ℝ[X]} (hx : p.eval x = 0)
    (hd : (derivative p).eval x ≠ 0) (q : ℕ → ℝ[X])
    (hq : ∀ t : ℝ, Tendsto (fun n => (q n).eval t) atTop (𝓝 (p.eval t)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ y ∈ (q n).roots, dist y x < ε := by
  obtain ⟨d, hd₀, hdε, hs⟩ := simpleRoot_sign hx hd hε
  have hev : ∀ᶠ n in atTop, (q n).eval (x - d) * (q n).eval (x + d) < 0 :=
    ((hq (x - d)).mul (hq (x + d))).eventually (gt_mem_nhds hs)
  filter_upwards [hev] with n hn
  have hnz : q n ≠ 0 := by intro h; simp [h] at hn
  have hl : x - d ≤ x + d := by linarith
  have hex : ∃ y ∈ Set.Icc (x - d) (x + d), (q n).eval y = 0 := by
    rcases mul_neg_iff.mp hn with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact intermediate_value_Icc' hl (q n).continuousOn ⟨hb.le, ha.le⟩
    · exact intermediate_value_Icc hl (q n).continuousOn ⟨ha.le, hb.le⟩
  obtain ⟨y, ⟨ha, hb⟩, hy⟩ := hex
  refine ⟨y, (mem_roots hnz).mpr hy, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Choose a nearest real root when one exists. No degree bound on the sequence is needed. -/
theorem simpleRootLimit {x : ℝ} {p : ℝ[X]} (hx : p.eval x = 0)
    (hd : (derivative p).eval x ≠ 0) (q : ℕ → ℝ[X])
    (hq : ∀ t : ℝ, Tendsto (fun n => (q n).eval t) atTop (𝓝 (p.eval t))) :
    ∃ y : ℕ → ℝ, Tendsto y atTop (𝓝 x) ∧
      ∀ᶠ n in atTop, q n ≠ 0 ∧ (q n).eval (y n) = 0 := by
  classical
  have hmin (n : ℕ) :
      ∃ y : ℝ, ∀ z ∈ (q n).roots, y ∈ (q n).roots ∧ dist y x ≤ dist z x := by
    by_cases h : (q n).roots.toFinset.Nonempty
    · obtain ⟨y, hy, hle⟩ := (q n).roots.toFinset.exists_min_image (fun t => dist t x) h
      exact ⟨y, fun z hz => ⟨Multiset.mem_toFinset.mp hy, hle z (Multiset.mem_toFinset.mpr hz)⟩⟩
    · exact ⟨x, fun z hz => (h ⟨z, Multiset.mem_toFinset.mpr hz⟩).elim⟩
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice hmin
  refine ⟨y, Metric.tendsto_nhds.mpr ?_, ?_⟩
  · intro ε hε
    filter_upwards [simpleRoot_near hx hd q hq hε] with n hn
    obtain ⟨z, hz, hzx⟩ := hn
    exact (hy n z hz).2.trans_lt hzx
  · filter_upwards [simpleRoot_near hx hd q hq zero_lt_one] with n hn
    obtain ⟨z, hz, _⟩ := hn
    exact mem_roots'.mp (hy n z hz).1

end OrbitProof
