module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Power
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Seed

/-!
# Trigger for detection via mixed seeds

Interface between §12 and §§13–14. At the intended dock, we'll
need to solve seed generation for a venue that has already passed
its validation and been fitted with action obeying its law.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dock

open ArithmeticIntersections Arith FundamentalCurve Pairing Forms Tower Scope
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {k : Type} [Field k]

/-- Supply of seeds in the venue. -/
def Supply [Points k] (D : Dock T k) (m : Metering D.U.K) (n : ℕ) : Prop :=
  ∀ (M : Mosaic T n) (C : Fan.Chart T n)
    (v : (D.venue M C).Valid) (a : v.hall.Action), a.Law → (v.colors a).Seeds m

/-- Dock criterion (geometry-independent). -/
class Trigger : Prop where
  detect {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    {k : Type} [Field k] [Uncountable k] [Points k] [Points.HeightAPI k]
    {D : Dock T k} {m : Metering D.U.K} :
    D.Ready → D.U.s.MeanBound → m.Anchors →
    ∀ {n}, 0 < n → D.Supply m n → D.Power m n

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dock
