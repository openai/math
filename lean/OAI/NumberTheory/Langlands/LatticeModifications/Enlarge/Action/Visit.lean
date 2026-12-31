module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Action.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PowerAPI

/-!
# Credentials to price in a faster role

* `Visit`: component/actor credentials.
* At full mode the prices are complete.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Action

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}]

/-- Credentials such as the join principle at a possibly different actor
than the Case's wire category. -/
structure Visit (c : StageRightRaw.Case) {N M : Ac.{0}}
    [Tensor N] [Abel N] [Measured N] [Tensor M] [Abel M] [Measured M]
    (i : TFun N M) (d : TFun M (c.f.A c.U)) : Prop where
  lengths : AllLengths N ∧ AllLengths M
  current : Pair.Current M
  scale : d.Scales 1
  neutral : i.Scales 1
  join : Law.JoinPrinciple N
  rote : c.R.stock.A.Rote (i.seq d)

theorem Offer.complete [DG.Db.Law] [CanvasLaw]
    {c : StageRightRaw.Case} (o : Offer c .full)
    {z} (hz : z ∈ c.F.cone.tube) :
    ((c.stamp.address c.F.cone .full).P.price z).Complete :=
  (o.expansion.receipt.profit.lease.1.ready.complete .full hz).price

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Action
