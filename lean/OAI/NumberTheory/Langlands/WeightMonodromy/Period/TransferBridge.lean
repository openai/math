module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Star
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Portals
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Furnace

/-!
# Period transfer bridge API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands.Adic Sight
universe u

def TransferBridge : Prop :=
  ∀ {r : Run} {X : GradeSeq.{0,0} UFrame.omega} {b : Bay r}
    {Key : ℕ → Drift r.P.p → Type u} (R : b.Routing X) (K : ∀ i, Bank (X.sys i) (Key i))
    (g : b.Story) (p : Portals r),
    R.Sound → R.Jensen K → g.Sound → g.Star R K → g.Furnace → p.Valid →
    g.triptych.Transfers p.pens

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
