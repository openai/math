module
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Quartz
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Check
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide.Gobo

/-! # Quartz rail mounting at a booth -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
open PIT Supply Wall Emission Peak Cleaver _root_.CategoryTheory DG

variable [Serre.Available.{0}]
  {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {R : Roster} {S : Wall.Shape R}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {P : Counter S F} {D : Deposit (m.station U F) (x.wide p m) P}
  {b : x.Buttons} {j : ℕ → ℕ} {u : x.Daywheel b j m F}
  {H : F → ℚ}


variable (D) in
abbrev Pass :=
  Welcome (R := (x.machine m).R) ((x.stage U).bill F m) D.paint.bill 0

variable (D) in
abbrev paidEye :=
  Slide.PaidEye (V := D.paint.bill.studio) D.berth.mint

abbrev metal (D : Deposit (m.station U F) (x.wide p m) P) :=
  D.berth.mint.metal

variable (d : D.Pass)

abbrev alloy :=
  D.berth.mint.pull (H := ((x.stage U).bill F m).studio.heart) d.login.af

abbrev sight :=
  ((x.stage U).bill F m).studio.Sightline F.cone .direct (alloy d)

variable (D) in
abbrev pay (f : D.berth.feasible) :
    D.paint.bill.test.Rep D.metal.C ⟶ (D.drawer f).C :=
  (D.berth.till f).home.delay F.cone P.dir.old

variable {f : D.berth.feasible}
  {θ : (x.venue U .direct F m).C ⟶ (D.drawer f).C}

variable (D f θ) in
abbrev Slip :=
  ((x.scene U F m).gen .direct).post θ.h ≅ (D.berth.seed.pre D.door).post (D.pay f).h

namespace Fits

theorem wallSeen [DayLaw] (h : D.Fits b j) :
    ((x.stage U).bill F m).Production F.cone (F.light j) :=
  h.age.choose_spec.polished.toProduction

theorem officeSeen [DepositLaw] (h : D.Fits b j) :
    D.paint.bill.Stocked (F.light j) :=
  h.served.polished.toStocked

end Fits

namespace Quartz

abbrev wallPen (q : D.Quartz u) :
    ((x.stage U).bill F m).studio.test.Pencil (F.degrees j) (north F.plainHead F.rays) :=
  q.bare.calibrated.pencil

abbrev officePen (q : D.Quartz u) :
    D.paint.bill.studio.test.Pencil (F.degrees j) (north P.ledger.heading F.rays) :=
  q.paid.calibrated.pencil

variable [DepositLaw] [DayLaw]

theorem plate (q : D.Quartz u) (h : D.Fits b j) {i a}
    (g : (((x.stage U).bill F m).studio.film q.wallPen).live i a) :
    Visit (R := (x.machine m).R) ((x.stage U).bill F m |>.gantry d.src) (D.paint.bill.gantry d.tgt)
      0
      (((x.stage U).bill F m).plate i (q.wallPen.f.obj a).val)
      (D.paint.bill.plate (D.door.obj i) (q.officePen.f.obj a).val) :=
  d.plate q.slider h.wallSeen.basic h.officeSeen.basic
    (q.bare.loaded h.wallSeen.toSetup) (q.along.loaded h.officeSeen.toSetup) g

variable [CastLaw]
def glide (q : D.Quartz u) (h : D.Fits b j) :
    Slide.RollSlide q.wallPen q.officePen D.berth.mint d.login.af D.door :=
  (Slide.gobo h.wallSeen.cast h.officeSeen.cast
    q.bare.calibrated q.paid.calibrated
    (d.slides q.slider h.wallSeen.basic h.officeSeen.basic
      (q.bare.loaded h.wallSeen.toSetup) (q.along.loaded h.officeSeen.toSetup))).post
      D.berth.mint.up

theorem glide_iso (q : D.Quartz u) (h : D.Fits b j) (i a g) :
    (q.glide d h).iso i a g =
      D.berth.mint.up.mapIso (Welcome.toIso (d.login.iso (q.plate d h g))) :=
  rfl

end Quartz
end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
