module

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Score.Versicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Future
public import OAI.NumberTheory.Langlands.Gantry
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Carnival
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Pilot

/-!
# Through the paid aperture

A bare and a paid observation share the same horizontal spectator
category. Cast the action using the diagonal, to use the current
horizontal system (the coefficient test will be identity). Corresponding
curtains are compatible: *paid* credit reading the illuminated Euler
writer is admitted along the *bare* camera, via a shared carriage of
this spectator on bare and paid seed edges. Therefore as in `BP.Score.Versicle`,
the charge belongs to the refrain space if repaid under replay.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT DG Lab

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {F : Face} {m : f.records I} {c : Seal.Mode}

omit [Serre.Available] [Db.Law] in
lemma Starlight.Bright.hello (h : f.Bright) :
    Greeting (f := f) (.id f.H) :=
  ⟨fun _ => rfl, h.current.join, h.rote⟩

abbrev Starlight.invitee (f : Starlight) (U : UFrame I) :=
  (TFun.id f.H).seq (U.rankedDiagT f.H)

section

variable {O : Objective (f.years I) U F m} {e : Spool f U} {g : Focus O}

abbrev Camera.hostId (k : Camera e g) : Performance O.venue.C f.H :=
  k.showpiece.restrict (f.invitee U)

lemma Camera.hostId_festive [AllLengths f.H]
    (k : Camera e g) (movie : Cinematic g) (h : f.Bright) :
    O.venue.Festive k.hostId := by
  obtain ⟨a, b⟩ := movie.lively h.hello k
  exact ⟨a, fun {z} hz => b z hz, fun x {_} hz => k.scale h.hello hz x⟩

end

abbrev Refrains (α : (f.bare U F m c).Acc) (χ : (f.bare U F m c).C → ℂ) : Prop :=
  ∀ (b : StarFinder f U F m c) {e : Spool f U} (k : Camera e b.focus),
    χ ∈ (f.bare U F m c).venue.refrain k.hostId α

open XP

variable [Price.InitialAPI] [BookLaw] [SealLaw]
  [CoreLaw] [DayLaw] [CastLaw] [CanvasLaw] [Service] [NacelleLaw]
  [AllLengths f.H] [CurtainLaw f.H]
  {α : (f.bare U F m c).Acc} {t : Narrow (f.years I)}
  {χ : (f.bare U F m c).C → ℂ}

theorem lantern (h : f.Bright) (ci : U.CI)
    {a p s} (back : t.Backed U F a m p s)
    {z r K} (score : BP.Score c (railPath F) (t.gadget U F a m z) r K χ)
    (exact₀ : r.exact)
    (trip : BP.Trip c (railPath F) (t.gadget U F a m z) U
      (fun _ => t.gadget U F a m z) α 1) :
    Refrains α χ := by
  intro b e k
  obtain ⟨n⟩ := NacelleLaw.get
  have age := back.choose_spec.age
  have bare := age.prod.valid
  have paid := back.life.polished.toProduction.valid
  have day := CoreLaw.day (f := f) h.inert age c
  have night := CoreLaw.night (f := f) h.inert back z
  obtain ⟨d⟩ := night.find
  obtain ⟨u⟩ := (night.movie d).mount e
  have bareRide := (n.rides (u := k.cue) bare k.plays).restrict (f.invitee U)
  have bareFest := k.hostId_festive (day.movie b) h
  have paidFest := u.hostId_festive (night.movie d) h
  refine score.versicle (back.valid c z) exact₀
    ⟨bareFest, bareRide, bare.acoustic c⟩ paidFest ?_ ci trip
  exact ((n.rides (u := u.cue) paid u.plays).yaw
    (relief.reindex 0 (fun _ _ => le_rfl))).restrict (f.invitee U)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
