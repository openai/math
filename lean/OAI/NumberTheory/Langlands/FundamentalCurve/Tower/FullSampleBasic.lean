module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SampleProjection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SameGerms.SampleCongruent
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleTransition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeSampleBasic

/-!
# Comparison of level samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

variable {B : Base} {T : Tower B} [T.Valid] {A : B.R.Bundle} {X : A.Cut}

namespace Level

variable [B.Valid] [SecondCountableTopology T.K] {L M : T.Level}

theorem projects [LevelSampleAPI] (h : L ≤ M) :
    M.sample.Projects L.sample (projOfLE h) where
  surjective := projOfLE_surjective h
  selected γ := iff_of_true (M.selected γ) (L.selected γ)
  theta := LevelSampleAPI.theta h

theorem sample_core_mono [LevelSampleAPI] (h : L ≤ M) (hx : L.sample.Core A X) :
    M.sample.Core A X :=
  (projects h).quotient.core hx

theorem sample_act_projOfLE [LevelSourceAPI] (h : L ≤ M) (hx : L.sample.Core A X)
    (z : TimeGroup M.K) :
    L.sample.act A (TimeGroup.map (projOfLE h) z) X = M.sample.act A z X :=
  (projects h).quotient.act M.sample_action hx z

end Level

namespace Proj

variable {q : LieQuotient T.K} {m : PrimeMotion B.P q.G}
  (hp : T.Proj m (TimeGroup.map q.proj)) (hm : m.IsLevel)

include hp hm

theorem sample_theta (γ : ReturnGerm B.P) :
    γ.theta m.sample = γ.theta (Level.lie q).sample := by
  have h : m.Transition (T.motion q) (TimeGroup.map (.id _)) :=
    (hp.transition_iff (T.proj_motion q) hm _).mpr rfl
  exact h.theta_map γ

theorem sameGerms : m.sample.SameGerms (Level.lie q).sample where
  selected γ := iff_of_true (m.selected_of_sparse hm.retained_mem γ)
    ((T.motion q).selected_of_sparse (T.isLevel q).retained_mem γ)
  theta := hp.sample_theta hm

theorem sample_core (A : B.R.Bundle) (X : A.Cut) :
    m.sample.Core A X ↔ (Level.lie q).sample.Core A X := by
  rw [(hp.sameGerms hm).core A]

theorem sample_act (z : TimeGroup q.G) :
    m.sample.act A z X = (Level.lie q).sample.act A z X := by
  rw [(hp.sameGerms hm).act A]

theorem sample_sections (k : KernelSource B.R q.G) (w : ℝ) (A : B.R.Bundle) (X : A.Cut) :
    k.sections m.sample w A X = k.sections (Level.lie q).sample w A X :=
  congrFun ((hp.sameGerms hm).sections k w A) X

end Proj
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
