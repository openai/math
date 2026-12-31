module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Passive
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Passive.PassiveReturn

/-!
# Passive coefficient closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp

theorem passiveClosure [HaveCanSpec] [TwistAPI]
    (u : ∀ B : Base, [B.Valid] → GaugeUnique B) : PassiveAPI := by
  exact ⟨fun {B} _ {P} hp hr => Passive.build P (u B) hp hr⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
