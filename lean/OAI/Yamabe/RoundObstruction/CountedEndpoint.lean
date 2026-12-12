module

public import OAI.Yamabe.Monopole.QuarticBoundsDef
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Fredholm.ClosedEquations
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation

/-!
# Degree hypotheses at a path endpoint

The endpoint condition specifies the absolute degree at the target charge and excludes solutions
at all lower charges. Its Sobolev formulation is used to transport the count.
-/

namespace OAI

set_option maxSynthPendingDepth 8

public section

namespace Yamabe.RoundObstruction

open Set Yamabe.Manifolds Yamabe.Monopole Yamabe.Fredholm Yamabe.Clutching
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X] [ConnectedSpace X] [Boundaryless X]

/-- A good equation with a quartic coercivity bound, total degree `n`
(in absolute value) at the target charge, and no solutions at strictly
lower charges. More precisely, the degree is for some bundle at the
target charge: all solutions on it, with the full gauge cut. The
lower-charge exclusion, on the other hand, is for all compatible bundles
in that range. -/
structure CountedEndpoint (o : Orientation X) (P : Bundle X SO4) (q : Equation X) (n : ℕ) : Prop where
  regularBundle : P.Regular ⊤
  regularBackground : q.RegularBackground P
  orientation : q.solderForm.orient = o
  coercive : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, q.Coercive C x
  counted : ∃ B : Bundle X SpinGaugeGroup, B.Regular ⊤ ∧ B.rotationBundle = P ∧ charge o B.adjointGaugeBundle = target ∧
    IsolatedLocus q B univ (fun _ => True) ∧ HasIntegralCount q B univ ∧
      Fredholm.count q B univ (fun _ => True) = n
  noLowerSolutions : ∀ B : Bundle X SpinGaugeGroup, B.Regular ⊤ → B.rotationBundle = P → charge o B.adjointGaugeBundle < target →
    ∀ z : Configuration X, B.SmoothConfig ⊤ z → q.operator B z ≠ 0

open Yamabe.Gauge

/-- The uncut Sobolev problem has a well-defined total count with
absolute value `n`. -/
structure SobolevDegree (q : Equation X) (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
    (n : ℕ) : Prop where
  fredholm : Degree.FredholmEquation (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) 0
  orientable : Degree.Orientable (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder)
  isolatedLocus : Degree.IsolatedLocus (configurationAction B (gaugeOrder+1)) (monopoleMap B q gaugeOrder) {x | monopoleMap B q gaugeOrder x = 0}
  degree : Degree.absoluteDegree (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder)
    (monopoleMap B q gaugeOrder) {x | monopoleMap B q gaugeOrder x = 0} = n

/-- Endpoint count hypotheses for use in path comparison, stated for
the underlying Sobolev problems. -/
structure SobolevEndpoint (o : Orientation X) (P : Bundle X SO4) (q : Equation X) (n : ℕ) : Prop where
  counted : ∃ (B : Bundle X SpinGaugeGroup) (_ : Fact (B.Regular ⊤)),
    B.rotationBundle = P ∧ charge o B.adjointGaugeBundle = target ∧ SobolevDegree q B n
  noLowerSolutions : ∀ (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)], B.rotationBundle = P → charge o B.adjointGaugeBundle < target →
    ∀ x, monopoleMap B q gaugeOrder x ≠ 0

end Yamabe.RoundObstruction

end

end OAI
