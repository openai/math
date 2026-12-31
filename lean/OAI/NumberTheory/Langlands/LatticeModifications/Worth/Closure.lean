module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Earnings
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Companion
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.LayoutClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Summit.Earns.Finish
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.VitalClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Backdrop
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.BasesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BoxesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ActClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.TollBridgeClosure

/-! # Joint coupon chamber -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes} {H : Fleet R p}
  {S : FieldSetup F}

open Wall

theorem service [Vent] [Roofs] [VentLaw] {g : Sovereign}
    (hr : H.Rigorous) (hw : H.SweepLaw.{0}) (hd : 0 < S.clock.totalDim)
    (hs : S.Strong p) (hg : g.Prosperous) (l : S.Scope p) :
    Service H l g := by
  have := haveLocale
  have := Campaign.haveLayout
  have := Campaign.haveLandings'
  have := actKit.{0}
  have := Campaign.recitalLaw_supply.{0,0,0}
  exact backdrop hd (hr.boxLaw hw) (haveBases hr hw hd hs l)
    (Closure.vital hr hw hs l)
    (Bay.stock hr hw hd hs l) (Dispatch.ready H l)
    hg (fun a => (hg a).deals)

end OAI.NumberTheory.Langlands.LatticeModifications.Worth
