module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.PointedArc
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.LocalFlow

/-!
# Analytic motion on a sprig

In an algebraic arc neighborhood, this is local inversion at the anchor
in parameter and marked base point. Uses `Sheet.flow`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Filter
open scoped _root_.Topology

namespace PointedArc

variable {H : Hall} (S : PointedArc H)

/-- As a germ. -/
def walk (x : H.Mark) (s : ℂ) : S.J.Mark :=
  Sheet.flow (some S.sheet) (S.sect.lift x) s

structure Steps : Prop where
  zero (x : H.Mark) : S.walk x 0 = S.sect.lift x
  near : ∀ᶠ a in 𝓝 (H.zero, (0 : ℂ)),
    ContinuousAt (Function.uncurry S.walk) a ∧
    S.base.lift (S.walk a.1 a.2) = a.1 ∧
    S.J.loc (S.walk a.1 a.2) S.tip = a.2
  left : ∀ᶠ y in 𝓝 S.J.zero, S.walk (S.base.lift y) (S.J.loc y S.tip) = y

end PointedArc

/-- Facts specifying `walk`. -/
class Wake : Prop where
  steps {H : Hall} (S : PointedArc H) : S.Steps

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
