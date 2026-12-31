module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Primer
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip.ScheduleInput.Joint
import OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip.Sheet
import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Siting.Ticket

/-!
# Authority from the day laws (at concrete geometry)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip

open ArithmeticIntersections Arith Supply Solo TraceCharge Inspector
open Moray Wall Filigree Billet
set_option autoImplicit false
open scoped AG.Concrete Concrete

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S} {D : Daylight S} {r : Reservoir} {c : Census}
  (primer : Primer W r) (sage : Sage W D r c)
  {ι : Type}

section
variable (s : Siting W)
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]

include primer sage in
/-- For Cert. Day authority for any prescription. -/
lemma singleSheet {Q : (s.g.shape s.g.base).Center}
    (t : ι → Locker.Request Q) (v : ι → S.FanMap)
    (valid : ∀ i, (t i).Valid)
    (disj : Pairwise fun i j => Disjoint ((v i).coin s.P.l) ((v j).coin s.P.l))
    {K f} (cov : Cove s.g K s.P.t f s.j) :
    ∃ p : ∀ i, (t i).Package, ∃ Y o, Sheet D r s f K p Y v o :=
  sheet s t v disj (sage.frond s.P.toDonor).fuel cov
    (primer.armoire s.P.toDonor s.ready.ordinary) valid

end

namespace ScheduleInput

variable {R : Type} {L : Lineup W R} {m : L.Seal} (z : ScheduleInput L) (i : R)
  [MarkActionLaws (z.site i).roster.p (z.site i).roster.k (z.site i).roster.n (z.site i).roster.E]

def Redeems (r : Reservoir) (e : Exhibit L m) (p : (e.request i).Package) : Prop :=
  ∀ Y, ((e.request i).salon p Y).Stock r → TraceCharge.Stock r (z.site i) (e.request i) p Y

include primer in
omit [Serre.Available] in
/-- Rowwise token choice yields funding with a redemption guarantee. -/
lemma tokens (e : Exhibit L m) (valid : (e.request i).Valid) :
    ∃ p : (e.request i).Package, (∃ Y, ((e.request i).salon p Y).Stock r) ∧
      z.Redeems i r e p :=
  (z.site i).stockOption
    (primer.armoire (z.site i).P.toDonor (z.site i).ready.ordinary)
    (Q := L.center m i) (e.request i) valid

include primer sage in
/-- At a row, for issued stamp families. Worksheet with an option at any
qualified hardware through ordinary sharing. -/
lemma multiSheet (a : ι → Item m) (g : ι → StampFamily L)
    (disj : Pairwise fun k k' =>
      Disjoint ((a k).v.coin (L.donor i).l) ((a k').v.coin (L.donor i).l))
    (redeem : ∀ k, z.Redeems i r (a k).e ((a k).p i))
    {f} (cov : z.cove i f) (issued : ∀ k, z.Issued D r c f (a k) (g k)) :
    ∃ o, z.Worksheet i D r f a o ∧
      ∀ w d n H plan, Prepared (z.site i) d n →
        z.pack.Shares f d plan i n → z.t.Annotates d → d.Covers f → Eligible (z.site i) H →
        z.Credentials D r i f a g o w d n H plan := by
  obtain ⟨o,work⟩ := z.worksheet i sage cov issued redeem disj
  refine ⟨o,work,?_⟩
  intro w d n H plan
  exact credentials (w := w) (sg := sage) (cov := cov) (issued := issued)
    (z := z) (i := i) (primer.armoire (z.site i).P.toDonor (z.site i).ready.ordinary)
    work

end ScheduleInput
end OAI.NumberTheory.Langlands.LatticeModifications.TraceTrip
