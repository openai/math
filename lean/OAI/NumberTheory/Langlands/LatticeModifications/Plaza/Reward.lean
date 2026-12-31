module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Wage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Salon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AmberFlare
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.FanChip

/-!
# Unary Creator wage
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza
open ArithmeticIntersections Arith Supply Emission Rush XP Moray Filigree Wall Solo AG AG.Space
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  [HaveLocale] {W : Palace S} [W.Installed] [Payroll W]
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable (P : Pulp W)
  [ChowBM (P.l.roster Unit).k] [Biv (Space (P.l.roster Unit).k)]
  [Good (pt (P.l.roster Unit).k)] [AG.Orientation (P.l.roster Unit).k]
  [MarkActionLaws (P.l.roster Unit).p (P.l.roster Unit).k
    (P.l.roster Unit).n (P.l.roster Unit).E]
  [ChainOrientation (P.l.roster Unit).p (P.l.roster Unit).k
    (P.l.roster Unit).n (P.l.roster Unit).E]
  [TileOrientation (P.l.roster Unit).p (P.l.roster Unit).k
    (P.l.roster Unit).n (P.l.roster Unit).E]
  [WTProgram (P.l.roster Unit)]

/-- Royal price for the marker of a fan at the given rank appointment,
unscaled. Sum over auxiliary degrees of WT income applied to the
corresponding class action; see `Bounty.price_apply`. -/
def reward {g : Rise P.l Unit} (s : Salon g) (z : g.Tags)
    (G : Face) (j : ℕ) {d : Diadem g} (k : Crown d)
    (mode : Seal.Mode) (b : U.Branch V) (w : J → ℝ) (i : P.SeatPad U)
    (f : S.FanMap) :
    ((P.seat.years I).venue U mode G i.data).C.Obj → ℂ :=
  fun Z => (P.rankWage z G j k mode b w i).price
    s.flare.base.i s.flare.m s.flare.made Z (fanChip f P.l)

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza
