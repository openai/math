module

public import OAI.NumberTheory.Langlands.LatticeModifications.Back
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.TellerWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.LibrationCrop
import OAI.NumberTheory.Langlands.LatticeModifications.Evenfall
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Turnip.Electrode
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Irrigate
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.Certify

/-!
# Paid return

Solve the same puzzle as for bare hinge movement (`EveningLaw`) but
now at paid counters and all eligible runway planks.
Squeeze enters the vacuum arrow calculation: rather than bare
clear view, use office monitor on generator probes; we test units
at all the yaws on the horizontal edges here, and use squeeze
at the cuts (both high and low) in that test. Thus we can invoke
Green resolution with the very same hedge but through the yaw
graph. The result `Airway.iso` shows that arrows delivering such
solver-backed generator assignments are isomorphisms.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open Lab DG PIT Emission Supply Wall _root_.CategoryTheory

private theorem reindex {α : Type} [AddCommGroup α] {eff : α → Prop}
    {f : α →+ α} (e : f = .id _) (h : ∀ d, eff d → eff (f d)) :
    relief.reindex f h = .id _ := by
  subst f
  rfl

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
  {U : UFrame I} {p : x.Wide} {b : x.Buttons} {j : ℕ → ℕ}
  {R : Roster} {S : Wall.Shape R} {F : Face} {m n : T.Records} {P : Counter S F}
  {D : Deposit (m.station U F) (x.wide p m) P}
  {E : Deposit (n.station U F) (x.wide p n) P} {w : Plank P.ι} {d d' : Deck U}

variable [TowerLaw] [DepositLaw] [BillingLaw] [CastLaw]

omit [TowerLaw] in
theorem Airport.moonlight (l : D.Airport b j) :
    D.paint.bill.Moonlight D.office.toViewer := by
  have v := l.fits.served
  have a := l.fits.aboard
  have h := (BillingLaw.bills l.fits.toPosted a a.trim).regular
  have strict : D.office.duo.Strict (m.station U F) :=
    fun X y e => (h.stretch X y e X (h.white e) le_rfl).2
  exact Playbill.moonlight_monitor v.polished.toStocked a.pad D.office v.sent.laws
    (D.office.monitor _ v.dawn.reg.rules) h.toRates strict

variable [CanvasLaw] [OpenWater]

theorem Airport.green (l : D.Airport b j) (u : P.Runway w) (c : Seal.Mode) :
    ((x.stage U).hedge m F).grove.Green ((D.concourse w).gen c) := by
  obtain ⟨_,a⟩ := l.fits.age
  have k := l.fits.aboard
  have h := (l.apron u).polished.toProduction
  have t : D.paint.bill.GreenThumb (Turnip.volts D.office.lamp (m.station U F)) :=
    l.moonlight.green h.toSetup h.basic.heading k (fun _ _ v => v.green) (fun _ _ e => e)
  exact h.green c t a.hedge_basic a.hedge_soil
    (Turnip.volts_strong (H := (x.stage U).hedge m F)
      k.toFoundation l.fits.floor a.scenery.regionSeed rfl)

namespace Airway
variable (u : P.Runway w) (a : D.Airway E (.id _))
  (l : D.Airport b j) (t : E.Airport b j)
  (v : x.Age U b j d F m) (v' : x.Age U b j d' F n)
  (i : d ⊆ d') (k : ∃ s ∈ d, ∀ z ∈ d', z.tempo ≤ s.tempo)

include u t v v' i k

theorem resolves (c : Seal.Mode) : ((E.concourse w).gen c).Resolves a.seed := by
  unfold seed Emission.Years.Painting.slide
  erw [reindex (Counter.Map.yaw_still a.left)]
  exact (a.stage.refuge
    ((x.stage U).retains v.decks v'.decks i k
      (.of_forall fun _ _ _ _ _ _ _ => trivial))
    v.hedge_soil.role (t.green u c)).resolves

include l

public theorem iso [SealLaw] {c φ}
    (points : (D.concourse w).Points c ((E.concourse w).sec c) (.id _)
      (((E.concourse w).gen c).pre a.seed) 1 φ) :
    IsIso φ := by
  have p := (l.apron u).polished.toProduction.valid
  have q := (t.apron u).polished.toProduction.valid
  have h := (Scene.Points.iff_at (p.bench c) (q.bench c) (Route.enters_id _)).mp points
  exact h.iso_of_resolves p.ready q.ready (p.tiny c) (a.resolves u t v v' i k c)

end Airway

omit [Serre.Available] in
public theorem roundTrip [Berth.HangarLaw] [BookLaw] [SealLaw] [Price.InitialAPI] : RoundTrip where
  back l t e v v' i k :=
    e.back l t (fun u _ _ points => (e.airway l t).iso u l t v v' i k points)

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
