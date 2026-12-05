module

public import OAI.Yamabe.Monopole.QuarticBoundsDef
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Fredholm.ClosedEquations
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation

/-! The endpoint condition records an absolute monopole degree of two at the target charge and excludes solutions at lower charges. -/

namespace OAI

/-!
# Calibrated endpoint predicate

This is the output of the localized degree and filling comparison arguments,
and the input to the final round metric obstruction.
-/

set_option autoImplicit false

public section

namespace Yamabe.RoundObstruction

open Set Yamabe.Manifolds Yamabe.Monopole Yamabe.Fredholm Yamabe.Clutching
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X] [ConnectedSpace X] [Boundaryless X]

/-- An equation with total degree of absolute value two at the target
charge and no solutions at strictly lower charges. -/
structure DegreeTwoEndpoint (o : Orientation X) (P : Bundle X SO4) (q : Equation X) : Prop where
  regularBundle : P.Regular ⊤
  regularEquation : q.RegularBackground P
  orientation : q.solderForm.orient = o
  coercive : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, q.Coercive C x
  degreeTwo : ∃ B : Bundle X SpinGaugeGroup, B.Regular ⊤ ∧ B.rotationBundle = P ∧ charge o B.adjointGaugeBundle = target ∧
    IsolatedLocus q B univ (fun _ => True) ∧ HasIntegralCount q B univ ∧
      Fredholm.count q B univ (fun _ => True) = 2
  noLowerSolutions : ∀ B : Bundle X SpinGaugeGroup, B.Regular ⊤ → B.rotationBundle = P → charge o B.adjointGaugeBundle < target →
    ∀ z : Configuration X, B.SmoothConfig ⊤ z → q.operator B z ≠ 0

end Yamabe.RoundObstruction

end

end OAI
