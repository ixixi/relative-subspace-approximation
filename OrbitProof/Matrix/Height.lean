module

public import OrbitProof.Matrix.Pack

/-! Uniform comparability with the height of the denominator on the retained rows. -/

@[expose] public noncomputable section
namespace OrbitProof.Products

open Matrix Finset Real

variable {I J H F : Type} [Fintype I] [Fintype J] [Fintype H] [Field F]

theorem lin_bound (x : J → ℝ) {q : J → ℤ} {M : ℝ} (h : ∀ j, |(q j : ℝ)| ≤ M) :
    |∑ j, x j * (q j : ℝ)| ≤ (∑ j, |x j|) * M := by
  rw [Finset.sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _))

theorem pack_compare (e : F →+* ℂ) (X : Matrix I J F) (Y : Matrix I H F) (b : I → F) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : J → ℤ) (h : H → ℤ) (p : I → ℤ), 1 ≤ vecHeight q →
      (∀ j, |(h j : ℝ)| ≤ vecHeight q) →
      (∀ i, residual e X Y b q h p i ≤ vecHeight q) →
      vecHeight q ≤ vecHeight (pack q h p) ∧ vecHeight (pack q h p) ≤ C * vecHeight q := by
  let B i := (∑ j, |(e (X i j)).re|) + (∑ j, |(e (Y i j)).re|) + |(e (b i)).re| + 1
  let C := 1 + ∑ i, B i
  have hB (i) : 0 ≤ B i := by unfold B; positivity
  have hC : 1 ≤ C := le_add_of_nonneg_right (sum_nonneg fun i _ ↦ hB i)
  refine ⟨C,hC,?_⟩
  intro q h p hq hh he
  let M := vecHeight q
  have hM := zero_lt_one.trans_le hq
  have hCM : M ≤ C * M := le_mul_of_one_le_left hM.le hC
  have hq' j : |(q j : ℝ)| ≤ M := (Int.norm_eq_abs _).symm.trans_le (norm_le_vecHeight q j)
  refine ⟨pack_height _ _ _ hM, height_le (hM.le.trans hCM) ?_⟩
  rintro ((j|i)|(_|j))
  · exact (hq' j).trans hCM
  · have hi : B i ≤ C :=
      (single_le_sum (s := univ) (f := B) (fun i _ ↦ hB i) (mem_univ i)).trans
        (le_add_of_nonneg_left zero_le_one)
    apply le_trans _ (mul_le_mul_of_nonneg_right hi hM.le)
    let a := ∑ j, (e (X i j)).re * (q j : ℝ)
    let b' := ∑ j, (e (Y i j)).re * (h j : ℝ)
    let c := (e (b i)).re
    have ha := lin_bound (fun j ↦ (e (X i j)).re) hq'
    have hb := lin_bound (fun j ↦ (e (Y i j)).re) hh
    have hc := le_mul_of_one_le_right (abs_nonneg c) hq
    change |(p i : ℝ)| ≤ B i * M
    calc
      _ = |a + b' + c - (a + b' + c - (p i : ℝ))| := by rw [sub_sub_cancel]
      _ ≤ |a + b' + c| + |a + b' + c - (p i : ℝ)| := abs_sub _ _
      _ ≤ (|a| + |b'| + |c|) + M := add_le_add
        ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) (he i)
      _ ≤ _ := by
        unfold B
        rw [add_mul, add_mul, add_mul, one_mul]
        exact add_le_add_left (add_le_add (add_le_add ha hb) hc) _
  · simpa [pack,Option.elim] using hq.trans hCM
  · exact (hh j).trans hCM

end OrbitProof.Products
