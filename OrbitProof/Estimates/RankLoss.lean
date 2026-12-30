module

public import OrbitProof.Estimates.RankTest
public import OrbitProof.Pivot.Moving

/-! # Uniform rank exclusion via scalar non-cancellation -/

public section
namespace OrbitProof

open Filter NumberField

theorem ScalarBound.rankThreshold {Ω : IntermediateField k ℂ} (hs : ScalarBound Ω) :
    RankThreshold Ω True := by
  intro K _ _ Y _ dmax m hm δ hδ
  obtain ⟨η,hη,he⟩ := hs.exclude_moving K Y dmax m hm δ hδ
  refine ⟨η,hη,fun _ => ?_⟩
  intro Z I J D M A _ _ _ _ _ _ _ _ _ τ W w a x g d t l p y₀ z₀ y z weight c f b P₀
    hdeg hy hz hw hW hH hN hh ha hr hwt
  exact hr.det (he Z I J D M τ W w a _ g d t l p y₀ z₀ y z
    (fun n => scaleNat (x (g.φ n))) (x ∘ g.φ) weight b
    (formalRows (k := k) c f) P₀ hdeg hy hz hw hW hN (ceil_scale_of_log hH)
    (.of_forall fun _ _ => by simp) hh ha hr.tensorPolynomial hr.nonzero
    hr.limit hwt hr.tensorResidual)

end OrbitProof
