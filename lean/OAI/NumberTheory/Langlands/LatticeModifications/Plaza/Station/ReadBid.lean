module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.ReadGap
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Port.Gas
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Beam

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Visit
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning

/-!
# Baseline change through pad change
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open Filter

open ArithmeticIntersections Arith Supply Solo Wall DG Emission Oriel XP
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [Db.Law] {W : Palace S}

variable {r : Reservoir} {D : Daylight S}

variable {I : Type} {U : UFrame I} {H : Station W U}

namespace Station

omit [VelocityKit.{0}] in
private lemma ordinary {c : Seal.Mode} {e : H.spool} (y : H.Y c e) : Ordinary y.O.root :=
  tendsto_const_nhds.congr (fun _ => (Bench.rank_unit _).symm)

variable [W.Installed] [Solo.Desk W] [Gusts W] {n : Census} (port : Port W D r n)
include port

omit [Db.Law] in
lemma Site.backY (s : H.Site D r) {q : H.Pulse} (clear : H.Clear D r false q)
    {d : Deck U} {m} (duty : H.p.RankDeck H.G d m) :
    (H.P.seat.lights q.o I).Backed U H.G H.a m (H.P.seat.dials I) H.p.degree :=
  port.rankBacking s.viable ⟨s.fair.harmonious.pos, s.fair.harmonious.lt⟩ duty clear

omit [Db.Law] in
lemma Site.backYHere (s : H.Site D r) {q : H.Pulse} (clear : H.Clear D r false q) :
    (H.P.seat.lights q.o I).Backed U H.G H.a H.recd (H.P.seat.dials I) H.p.degree :=
  s.backY port clear (Pulp.rankDeck s.fitsY H.nonemptyY)

omit [Gusts W] port [Db.Law] in
private lemma Site.readGround (s : H.Site D r) :
    (H.P.seat.years I).Ground (⊤ : TempoBand U) (H.P.seat.dials I)
      H.p.degree (H.p.patch I) H.G H.P.face :=
  ⟨(s.viable.duty.toAwake.dawn U).sunrise _, H.nonemptyY, (Pulp.rankDeck s.fitsY H.nonemptyY).sub⟩

variable [Dust.ChartKit] [GapWalk.Law]

variable {c : Seal.Mode} {e : H.spool} {y : H.Y c e} {ψ : (H.readCat c).Obj → ℂ}
  {i : (H.P.seat.script.theme I).Pad U}
  {R : Cuisine.Recipe U ((H.P.seat.years I).lamp i.data) (Anchor.Plaque S)}
  {e' : (H.readFrom i R).spool} {y' : (H.readFrom i R).Y c e'}

local notation "K" => H.readFrom i R
local notation "χ" => DMap.pull (H.readAlong i c) ψ

variable (s : H.Site D r) (s' : (H.readFrom i R).Site D r) (le : i.tempo ≤ H.i.tempo)
  (hc : c.up) (hψ : IsCharge (C := (H.readCat c).triCat) ψ)
include port s s' le hc hψ

lemma rootGap_repad {q : H.Pulse} (clear : H.Clear D r false q) {t : ℚ} (ht : 0 ≤ t) :
    (K).rootGap y' χ q t = H.rootGap y ψ q t := by
  have awake := s.viable.duty.toAwake
  have oath : Oath (⊤ : TempoBand U) (H.P.seat.dials I) H.p.degree
      (H.p.patch I) H.G H.P.face H.a (H.P.seat.lights q.o I) :=
    ⟨fun d => s.backY port clear ⟨⟨H.nonemptyY, d.over.toUnder, d.covers⟩, d.ok⟩,
      fun _ _ _ _ => H.P.seat.aligns q.o awake.ready⟩
  exact (GapWalk.Law.rule s.readGround oath hc).walk s'.fitsY s.fitsY le
    (ordinary y') (ordinary y) rfl ht hψ

variable [Morning W] [Theme.GrowLaw] [BareLaw] [Pair.Illum.CoreLaw] [Pair.Illum.MotionLaw]

open _root_.CategoryTheory in
omit [Gusts W] port hc [Dust.ChartKit] [GapWalk.Law] in
lemma baseline_repad :
    (K).baseline y' χ = H.baseline y ψ := by
  obtain ⟨f,_⟩ := (Pair.Illum.Visit.walk (f := H.star) (Morning.bright H.p s.attained).inert
    (bareLaw _ c).toBasicLaw s.readGround s'.fitsY s.fitsY le).visual
  exact hψ.iso ((f.directs.some.app _).symm ≪≫ f.reel.atSeat.untri)

end Station
end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
