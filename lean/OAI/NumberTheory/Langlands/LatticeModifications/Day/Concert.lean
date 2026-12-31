module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Overture
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time

public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Beaming.Dip
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Gains
import OAI.NumberTheory.Langlands.LatticeModifications.Performer
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.CareerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Kiosk
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Hardware.Install
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Chamber
import OAI.NumberTheory.Langlands.LatticeModifications.StageClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.CloseVacuum
import OAI.NumberTheory.Langlands.LatticeModifications.EagleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.WovenClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.PrintingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ToolsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Ink
import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Rails
import OAI.NumberTheory.Langlands.LatticeModifications.Day.MailDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.PermitBeam

/-!
# Era Gate and Overture at Day

Uses Crest hardware in a lit kiosk, mail credentials and performer career law.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

open Oasis Crest in
private theorem setup
    [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}] [Serre.Available.{0}]
    [StageKit] [Supply.Vacuum.VacuumKit] [CableKit] [SprintKit] [Lander.PrintedKit]
    [Persona.CareerLaw] [PIT.ShadeTools] [Custodian.PrintingKit] [Dust.ChartKit] [Theme.GrowLaw]
    {B : Backdrop} [QLinear B.N]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {Fnd : Foundry B S} {s : Fnd.Shop} {p : Nat.Primes} {l : S.Scope p} {H : Fleet B.rates p}
    {m : Place.Actual B p} (h : m.Warranty s l H)
    {a : S.QuakeShape} {D : Daylight S} (g : Dial l a) {A : BoxOffice.Board}
    (lights : KH.PointLights D m.outpost h.plate (m.tag h.polished s l))
    (auth : h.tape.Auth H) (hmail : h.tape.Mail H A) :
    Gate D (rig h) g ∧ Overture h D g := by
  constructor
  · apply (hardware h lights).gate
    · rw [h.fuel]
      exact hmail.mailbox.warm
    intro I U x W lic running
    obtain ⟨_,u,sn,rows⟩ := lic.pass.under
    exact Cuisine.Tide.Ready.of_cafe hmail.mailbox.warm hmail.cafe sn running u
      (rows _ (u.valid.first_mem u.nonempty)) lic.ok lic.pass.approval.twin lic.pass.covers
  · apply stock_overture ⟨auth, _, hmail.mailbox.licenses⟩
    intro I U x
    have m' : h.tape.Mail x.b.H A := x.fleet.symm ▸ hmail
    exact (x.play.performer m' x.ci).shines _

attribute [local instance]
    stageKit Supply.Vacuum.VacuumKit.proved cableKit sprintKit Lander.printedKit
    Persona.careerLaw PIT.shadeTools Custodian.printingKit Dust.chartKit themeGrow

open scoped Wall.OnPeak in
private theorem troupe [DayKit] :
    ∀ᶠ t : Day in Day.daytime, ∀ p, t.S.Strong p → ∀ e (l : t.S.Scope p)
      (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p))
      {a : t.S.QuakeShape} (g : Oasis.Dial l a) (D : Daylight t.S),
      KH.KioskPlus (B := t.W.bg) D (t.c.emblem l) h →
        Oasis.Gate D (Crest.rig h) g ∧ Crest.Overture h D g := by
  obtain ⟨s,hs⟩ := exists_sovereign
  filter_upwards [Day.packed, Day.mail] with t pk m p hp e l h a g D k
  exact setup h g k.points (pk p hp e l h).auth (m p hp e l h s hs)

theorem orchestra_beaming [DayKit] :
    ∀ᶠ t : Day in Day.daytime, ∀ D : Daylight t.S, D.Beaming t.c →
      ∀ p, t.S.Strong p → ∀ e (l : t.S.Scope p)
      (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p))
      {a : t.S.QuakeShape} (g : Oasis.Dial l a),
      Oasis.Gate D (Crest.rig h) g ∧ Crest.Overture h D g := by
  filter_upwards [troupe, Day.kiosk_beaming] with t tr k D beam p hp e l h a g
  exact tr p hp e l h g D (k D beam p hp e l h)

theorem orchestra [DayKit] :
    ∀ᶠ t : Day in Day.daytime, ∀ p, t.S.Strong p → ∀ e (l : t.S.Scope p)
      (h : (t.W.act p e).Warranty t.W.shop l (t.W.fleet p))
      {a : t.S.QuakeShape} (g : Oasis.Dial l a),
      Oasis.Gate t.d (Crest.rig h) g ∧ Crest.Overture h t.d g := by
  filter_upwards [troupe, Day.kiosk] with t tr k p hp e l h a g
  exact tr p hp e l h g _ (k p hp e l h)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
