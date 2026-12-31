module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bullseye.Shop
public import OAI.NumberTheory.Langlands.LatticeModifications.TopUp
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI

/-!
# Reel funds shop
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open PIT Supply Bullseye Wall Emission
open scoped Ac

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {R : Roster} {S : Wall.Shape R}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
    {p : x.Wide} {P : Counter S F}
    {D : Deposit (m.station U F) (x.wide p m) P}
    {b : x.Buttons} {n : ℕ → ℕ}

variable [Serre.Available.{0}]

abbrev plank (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) (P : Counter S F) :
    Bullseye (x.machine m) P.Yaw P.ι :=
  ⟨x.wharf m U F, ((x.stage U).hedge m F).grove, P.ledger.heading⟩

abbrev Deposit.paper (D : Deposit (m.station U F) (x.wide p m) P) :
    (plank x U F m P).Copy :=
  ⟨D.office, D.layer.toOrders, D.paint.bill.stamp⟩

namespace Deposit.Fits

variable [DepositLaw]

lemma letter (a : D.Fits b n) : Print D.paper P.footing.cone (F.light n) :=
  let g := a.served
  ⟨g.polished.toProduction,g.sent,g.exterior,g.polished.guard.trans g.keystone.guard⟩

lemma loaded [AngleLaw] (a : D.Fits b n) (c) :
    D.berth.Loaded (A := x.scene U F m) D.door c (F.light n) :=
  ⟨a.served.on_, a.sends.valid _, a.sends.sold _⟩

omit [DepositLaw] in
lemma supplies (a : D.Fits b n) {r : Reel (x.machine m) P.Yaw} (cap : D.Capital r) :
    Forge.Factory (fun i : P.footing.Ray =>
      r.forge (F.light n) (P.ledger.width i.val) (P.ledger.yaw i.val))
      D.paper.bill.edict (spokes I P) := by
  have : (x.wharf m U F).st.U.CI := a.ci
  have who := fun i : P.footing.Ray => cap _ _ (a.healthy.open_footing _ i.2)
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact Reel.Knits.stocks (s := (x.wharf m U F).st) (who i).2 _
  · exact Reel.Reliable.backs (w := x.wharf m U F) (who i).1 a.ledger
      (a.healthy.open_footing _ i.2) (t := D.teller) (n := F.light n) (by rw [← a.dim]; rfl) _

end Deposit.Fits

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
