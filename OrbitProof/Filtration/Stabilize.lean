module

public import Mathlib

/-! Countable stabilization and fractions evaluated as germs. -/

@[expose] public noncomputable section

open Filter MvPolynomial
open scoped nonZeroDivisors

namespace OrbitProof

variable {K : Type} [Field K] {ι : Type}

/-- The index in an eventual statement can depend on the polynomial. -/
def Stable (x : ℕ → ι → K) : Prop :=
  ∀ p : MvPolynomial ι K, (∀ᶠ n in atTop, eval (x n) p = 0) ∨
    (∀ᶠ n in atTop, eval (x n) p ≠ 0)

/-- One simultaneous subsequence. Convergence of each discrete coordinate
is eventual constancy of the corresponding zero test. -/
theorem stabilize [Countable K] [Countable ι] (x : ℕ → ι → K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Stable (x ∘ φ) := by
  classical
  let tests (n : ℕ) (p : MvPolynomial ι K) := decide (eval (x n) p = 0)
  obtain ⟨v, φ, hm, ht⟩ := CompactSpace.tendsto_subseq tests
  refine ⟨φ, hm, fun p ↦ ?_⟩
  have e := tendsto_pi_nhds.mp ht p
  rw [nhds_discrete, tendsto_pure] at e
  cases hv : v p with
  | false =>
    right
    filter_upwards [e] with n hn
    simpa [tests, hv] using hn
  | true =>
    left
    filter_upwards [e] with n hn
    simpa [tests, hv] using hn

theorem Stable.subseq {x : ℕ → ι → K} (hx : Stable x)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : Stable (x ∘ φ) := by
  intro p
  exact (hx p).imp hφ.tendsto_atTop.eventually hφ.tendsto_atTop.eventually

abbrev SeqGerm (K : Type) := Germ (atTop : Filter ℕ) K

scoped instance seqAlgebra : Algebra K (SeqGerm K) :=
  Algebra.ofModule
    (by
      intro r x y
      induction x using Germ.inductionOn with
      | _ x =>
        induction y using Germ.inductionOn with
        | _ y => exact Germ.coe_eq.mpr (.of_forall fun n ↦ smul_mul_assoc r (x n) (y n)))
    (by
      intro r x y
      induction x using Germ.inductionOn with
      | _ x =>
        induction y using Germ.inductionOn with
        | _ y => exact Germ.coe_eq.mpr (.of_forall fun n ↦ mul_left_comm (x n) r (y n)))

def germMap (K : Type) [Field K] : (ℕ → K) →ₐ[K] SeqGerm K where
  __ := Germ.coeRingHom atTop
  commutes' r := by
    change (Germ.ofFun (fun _ : ℕ ↦ r) : SeqGerm K) = r • (1 : SeqGerm K)
    exact Germ.coe_eq.mpr (.of_forall fun _ ↦ (mul_one r).symm)

theorem germMap_eq {x y : ℕ → K} : germMap K x = germMap K y ↔ x =ᶠ[atTop] y :=
  Germ.coe_eq

def germEval (x : ℕ → ι → K) : MvPolynomial ι K →ₐ[K] SeqGerm K :=
  (germMap K).comp (aeval (fun i n ↦ x n i))

theorem germEval_apply (x : ℕ → ι → K) (p : MvPolynomial ι K) :
    germEval x p = germMap K (fun n ↦ eval (x n) p) := by
  change germMap K _ = _
  congr 1
  funext n
  change ((Pi.evalAlgHom K (fun _ : ℕ ↦ K) n).comp
    (aeval (fun i m ↦ x m i))) p = _
  have h : ((Pi.evalAlgHom K (fun _ : ℕ ↦ K) n).comp
      (aeval (fun i m ↦ x m i))) = aeval (x n) := by ext; simp
  rw [h, aeval_eq_eval]

theorem Stable.unit {x : ℕ → ι → K} (hx : Stable x)
    {z : SeqGerm K} (hz : z ∈ (germEval x).range) (hne : z ≠ 0) : IsUnit z := by
  obtain ⟨p, rfl⟩ := hz
  change germEval x p ≠ 0 at hne
  change IsUnit (germEval x p)
  rw [germEval_apply] at hne ⊢
  rcases hx p with h | h
  · exact (hne ((germMap_eq.mpr h).trans (map_zero (germMap K)))).elim
  · let u := germMap K (fun n ↦ (eval (x n) p)⁻¹)
    have hu : germMap K (fun n ↦ eval (x n) p) * u = 1 := by
      unfold u
      rw [← map_mul, ← map_one (germMap K), germMap_eq]
      exact h.mono fun n hn ↦ mul_inv_cancel₀ hn
    exact ⟨⟨_, u, hu, (mul_comm _ _).trans hu⟩, rfl⟩

theorem Stable.domain {x : ℕ → ι → K} (hx : Stable x) :
    IsDomain (germEval x).range := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  refine ⟨⟨fun {z w} h ↦ ?_⟩, inferInstance⟩
  by_cases hz : z = 0
  · exact .inl hz
  right
  have hu := hx.unit z.property (fun e ↦ hz (Subtype.ext e))
  exact Subtype.ext (hu.mul_right_inj.mp ((congrArg Subtype.val h).trans (mul_zero _).symm))

/-- A field of germs containing the stabilized coordinates. No evaluation at
one common index, even for all nonzero denominators, is asserted. -/
theorem Stable.field {x : ℕ → ι → K} (hx : Stable x) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (τ : M →ₐ[K] SeqGerm K)
      (X : ι → M), ∀ i, τ (X i) = germMap K (fun n ↦ x n i) := by
  let D := (germEval x).range
  let : IsDomain D := hx.domain
  let M := FractionRing D
  have hunit : ∀ b : ↥(nonZeroDivisors D), IsUnit (D.val b) :=
    fun b ↦ hx.unit b.val.property (fun h ↦ nonZeroDivisors.ne_zero b.property (Subtype.ext h))
  refine ⟨M, inferInstance, inferInstance, IsLocalization.liftAlgHom hunit,
    fun i ↦ algebraMap D M ((germEval x).rangeRestrict (X i)), fun i ↦ ?_⟩
  rw [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  change germEval x (X i) = _
  rw [germEval_apply]
  simp

theorem stabilize_field [Countable K] [Countable ι] (x : ℕ → ι → K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (τ : M →ₐ[K] SeqGerm K)
        (X : ι → M), ∀ i, τ (X i) = germMap K (fun n ↦ x (φ n) i) := by
  obtain ⟨φ, hm, hs⟩ := stabilize x
  exact ⟨φ, hm, hs.field⟩

variable {M : Type} [Field M] [Algebra K M] (τ : M →ₐ[K] SeqGerm K)

theorem germ_rep (z : SeqGerm K) : ∃ f : ℕ → K, germMap K f = z := by
  induction z using Germ.inductionOn with
  | _ f => exact ⟨f, rfl⟩

theorem eventual_ne {x : M} {f : ℕ → K} (hf : τ x = germMap K f) (hx : x ≠ 0) :
    ∀ᶠ n in atTop, f n ≠ 0 := by
  obtain ⟨g, hg⟩ := germ_rep (τ x⁻¹)
  have h : germMap K (f * g) = germMap K 1 := by
    rw [map_mul, ← hf, hg, ← map_mul, mul_inv_cancel₀ hx, map_one, map_one]
  filter_upwards [germMap_eq.mp h] with n hn
  exact left_ne_zero_of_mul_eq_one hn

theorem eventual_sum_ne [Fintype ι] {u : ι → M} {f : ι → ℕ → K}
    (hf : ∀ i, τ (u i) = germMap K (f i)) (hu : LinearIndependent K u)
    {c : ι → K} (hc : c ≠ 0) :
    ∀ᶠ n in atTop, ∑ i, c i * f i n ≠ 0 := by
  have h : ∑ i, c i • u i ≠ 0 :=
    fun he ↦ hc (funext (Fintype.linearIndependent_iff.mp hu c he))
  have e : τ (∑ i, c i • u i) = germMap K (∑ i, c i • f i) := by
    simp only [map_sum, map_smul, hf]
  simpa [Finset.sum_apply] using eventual_ne τ e h

/-- After any embedding of constants the same fixed combinations are
eventually nonzero, even with coefficients in the extension field. -/
theorem eventual_embedded_ne [Fintype ι] {u : ι → M} {f : ι → ℕ → K}
    (hf : ∀ i, τ (u i) = germMap K (f i)) (hu : LinearIndependent K u)
    {k : Type} [Field k] (e : K →+* k) {c : ι → k} (hc : c ≠ 0) :
    ∀ᶠ n in atTop, ∑ i, c i * e (f i n) ≠ 0 := by
  let := e.toAlgebra
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero K hi
  have hne : (fun j ↦ g (c j)) ≠ 0 := fun h ↦ hg (congrFun h i)
  filter_upwards [eventual_sum_ne τ hf hu hne] with n hn h
  have he : ∑ j, f j n • c j = 0 := by
    simpa [Algebra.smul_def, mul_comm, RingHom.algebraMap_toAlgebra] using h
  have hg' := congrArg g he
  apply hn
  simpa [map_sum, map_smul, mul_comm] using hg'

end OrbitProof
