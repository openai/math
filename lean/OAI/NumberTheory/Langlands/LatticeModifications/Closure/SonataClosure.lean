module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Sonata
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.BoxesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.VitalOneClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TollBridgeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Equity

import OAI.NumberTheory.Langlands.BT.CAT

/-! Wiring the drum (joint banks via Sonata). -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Closure

open Wall PressureRoots

variable {F : Type} [Field F] [NumberField F]
variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {f : Fleet R p}
  {S : FieldSetup F}

theorem drum (rig : f.Rigorous) (sweep : Fleet.SweepLaw.{0} f)
    (l : S.Scope p)
    (c : Census) (rad : c.Radiant) (b : Bank)
    (more : b = .double ∨ (c.Ambi ∧ ReturnLaw l)) :
    Drum b f l c := by
  let : Campaign.WarrantLaw.{0,0} := Campaign.warrantLaw_supply
  intro haveSingle
  exact sonata (fun e => rig.rankLaw e.has) (rig.radio sweep l)
    (vitalOne rig sweep l) rad
    (by
      intro _ _ _ r _ hr _ _ _ _ G _ k X hx
      exact ⟨k.price_weak X hx G hr ⊤, k.ward_cost X hx G r _ _ ⊤ G.views⟩)
    more

end OAI.NumberTheory.Langlands.LatticeModifications.Closure
