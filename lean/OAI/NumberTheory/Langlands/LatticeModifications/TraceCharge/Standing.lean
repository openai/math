module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Visit
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Desk
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise

/-! # Standing to receive wages -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  (s : Siting W)

lemma Siting.brief {c} (k : Caliber s.g c) :
    s.P.Brief (beta s.g) s.G s.j k.k c :=
  ⟨s.ready.viable, s.ready.sub, s.ready.ordinary, s.ready.cove.slots,
    s.ready.cove.pins, k.cut, k.cut.fits, k.accept⟩

lemma Siting.panel : s.P.CoversPanel s.G := s.ready.basis

variable {s} [Serre.Available.{0}] [Reamp.{0}] [W.Installed]
  [Solo.Desk W] [DayLaw]

lemma Visit.staff (z : Visit s) (mode : Seal.Mode) :
    (((s.P.film s.P.pol).years (fun _ => z.H)).venue Rush.frame mode s.G z.m).Staffed :=
  let age := z.act.age s.ready.viable.toFits s.ready.viable.duty.warm
  (age.lights mode).staffed

lemma Siting.staff {I} {U : UFrame I} {i : s.P.SeatPad U}
    (fit : (s.P.patch I).Fits ⊤ s.G s.P.face i) (mode : Seal.Mode) :
    ((s.P.seat.years I).venue U mode s.G i.data).Staffed :=
  let deck := Pulp.rankDeck fit s.ready.cove.ne
  ((deck.age s.ready.viable.duty.toAwake).lights mode).staffed

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

