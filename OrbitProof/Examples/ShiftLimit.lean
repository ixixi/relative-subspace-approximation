module

public import Mathlib

/-! A real shift chosen by an infinite sequence of integer approximations. -/

@[expose] public noncomputable section

namespace OrbitProof.Approx

open Filter

theorem small_step (x : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∃ (r : ℕ) (m : ℤ), 0 < r ∧ |x * r - m| < δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt δ⁻¹
  have h : 0 < (n : ℝ) := (inv_pos.mpr hd).trans hn
  obtain ⟨r,hr,_,he⟩ := Real.exists_nat_abs_mul_sub_round_le x (Nat.cast_pos.mp h)
  refine ⟨r, round ((r:ℝ)*x), hr, ?_⟩
  rw [mul_comm x]
  apply he.trans_lt
  rw [one_div, inv_lt_comm₀ (by positivity) hd]
  linarith

theorem increments (x : ℝ) (q₀ : ℕ) (hq₀ : 0 < q₀) (p₀ : ℤ) :
    ∃ (q : ℕ → ℕ) (p : ℕ → ℤ), q 0 = q₀ ∧ p 0 = p₀ ∧ StrictMono q ∧
    ∀ n, dist (x * q n - p n) (x * q (n+1) - p (n+1)) <
      ((q n : ℝ) ^ (n+1))⁻¹ / 2 / 2 ^ n := by
  choose r m hr he using (fun n Q : ℕ =>
    small_step x (show 0 < (((max 1 Q : ℕ) : ℝ) ^ (n+1))⁻¹ / 2 / 2 ^ n by positivity))
  let q : ℕ → ℕ := Nat.rec q₀ (fun n Q => Q + r n Q)
  let p : ℕ → ℤ := Nat.rec p₀ (fun n P => P + m n (q n))
  have hq : StrictMono q :=
    strictMono_nat_of_lt_succ fun n => Nat.lt_add_of_pos_right (hr n (q n))
  refine ⟨q,p,rfl,rfl,hq,?_⟩
  intro n
  have h1 : 1 ≤ q n := hq₀.trans_le (hq.monotone (Nat.zero_le n))
  have h := he n (q n)
  rw [max_eq_right h1] at h
  rw [dist_comm, Real.dist_eq, show q (n+1) = q n + r n (q n) from rfl,
    show p (n+1) = p n + m n (q n) from rfl, Nat.cast_add, Int.cast_add]
  convert h using 2
  ring

theorem shift_limit (x : ℝ) (q₀ : ℕ) (hq₀ : 0 < q₀) (p₀ : ℤ) :
    ∃ (q : ℕ → ℕ) (p : ℕ → ℤ) (c : ℝ), q 0 = q₀ ∧ p 0 = p₀ ∧ StrictMono q ∧
    Tendsto (fun n => x * q n - p n) atTop (nhds c) ∧
    ∀ n, |x * q n - p n - c| ≤ ((q n : ℝ) ^ (n+1))⁻¹ / 2 ^ n := by
  obtain ⟨q,p,hq,hp,hmono,he⟩ := increments x q₀ hq₀ p₀
  let f (n : ℕ) := x * q n - p n
  have h1 (n : ℕ) : 1 ≤ (q n : ℝ) := by
    exact_mod_cast (show 1 ≤ q n from hq₀.trans_le (hq ▸ hmono.monotone (Nat.zero_le n)))
  have hdist : ∀ n, dist (f n) (f (n+1)) ≤ 1 / 2 / 2 ^ n := by
    intro n
    apply (he n).le.trans
    gcongr
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (h1 _))
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hdist)
  refine ⟨q,p,c,hq,hp,hmono,hc,?_⟩
  intro n
  let C := ((q n : ℝ) ^ (n+1))⁻¹ / 2 ^ n
  have ht : Tendsto (fun k => f (k+n)) atTop (nhds c) := hc.comp (tendsto_add_atTop_nat n)
  have hs (k : ℕ) : dist (f (k+n)) (f (k+1+n)) ≤ C / 2 / 2 ^ k := by
    rw [show k + 1 + n = k + n + 1 by omega]
    apply (he (k+n)).le.trans
    rw [pow_add (2:ℝ), ← div_div, div_right_comm _ ((2:ℝ)^k), div_right_comm _ 2]
    have hpos := zero_lt_one.trans_le (h1 n)
    have hb : (q n : ℝ) ≤ q (k+n) := by exact_mod_cast hmono.monotone (Nat.le_add_left n k)
    unfold C
    gcongr
    exact (pow_le_pow_right₀ (h1 n) (show n+1 ≤ k+n+1 by omega)).trans
      (pow_le_pow_left₀ hpos.le hb _)
  have h := dist_le_of_le_geometric_two_of_tendsto₀ hs ht
  rw [zero_add, Real.dist_eq] at h
  exact h

end OrbitProof.Approx
