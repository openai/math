module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Thin
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Punch.Landing
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget

/-!
# Panel relations quiet on the paid wedge at rank

Appointment rank venue, including in a slim palette.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush XP Moray Wall _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  (W : Palace S)

/-- At a unary rank appointment, on the whole paid XP venue:
derivative in a direction along bare slots with zero panels is zero. -/
structure Baste (D : Daylight S) (r : Reservoir) : Prop where
  rank
    {P : Pulp W} (v : P.Viable)
    {g : Rise P.l Unit} {M : Pantry g} {G : Face} (ne : G.Nonempty)
    {K j f o} (paid : P.Punch D r M K G j f o)
    {a} (ha : a ∈ Set.Ioo 0 (M.rate D K))
    {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w}
    (far : b.Far w) {i : P.SeatPad U} (fit : (P.patch I).Fits ⊤ G P.face i)
    (mode : Seal.Mode) {x} (hx : P.panels G x = 0) :
    ((P.seat.lights o I).venue U G a i.data mode).P.Silent (duo x 0)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
