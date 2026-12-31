module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.Edition
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Basic
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure

/-! Era primer: geometric readings at donors -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge

open Solo Moray ArithmeticIntersections Arith Supply Wall
set_option autoImplicit false

open scoped AG.Concrete Concrete

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  (W : Palace S) (r : Reservoir)

/-- Includes Armoire (to get geometry witnesses for valid requests),
and RHS laws. -/
structure Primer : Prop where
  action (A : Donor W) :
    MarkActionLaws (A.l.roster Unit).p (A.l.roster Unit).k (A.l.roster Unit).n (A.l.roster Unit).E
  proper (A : Donor W) :
    MarkProper (A.l.roster Unit).p (A.l.roster Unit).k (A.l.roster Unit).n (A.l.roster Unit).E
  armoire (A : Donor W)
      [MarkActionLaws (A.l.roster Unit).p (A.l.roster Unit).k (A.l.roster Unit).n (A.l.roster Unit).E]
      {g : Rise A.l Unit} (o : g.Ordinary) : Locker.Armoire g r
  edition (A : Donor W)
      [MarkActionLaws (A.l.roster Unit).p (A.l.roster Unit).k (A.l.roster Unit).n (A.l.roster Unit).E]
      [MarkProper (A.l.roster Unit).p (A.l.roster Unit).k (A.l.roster Unit).n (A.l.roster Unit).E]
      {g : Rise A.l Unit} (o : g.Ordinary) : Edition g

end OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge
