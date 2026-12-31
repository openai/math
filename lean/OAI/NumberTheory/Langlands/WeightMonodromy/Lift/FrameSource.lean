module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.FrameAPI
public import OAI.ArithmeticGeometry.Langlands.ZpMatRep
public import OAI.NumberTheory.Langlands.FRep.Labels

/-!
# Local semistable period input
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands

/-- Availability of semistable frames for effective de Rham representations. -/
def FrameSource [FF.Theory] [PeriodRings] : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ZpMatRep p (Gp p) ι), M.barRep.IsContinuous →
    M.barRep.DRAdmissible (.id _) →
    (∀ τ i, i ∈ M.barRep.htLabels (.id _) τ → 0 ≤ i) →
    ∃ w > 0, Nonempty (Frame M.qp w)

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
