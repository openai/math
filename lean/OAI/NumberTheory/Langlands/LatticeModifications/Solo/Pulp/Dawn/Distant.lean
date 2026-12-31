module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Escort
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Dawn
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Richer

/-!
# Appointment-local authentication by Dawn
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open Inspector Supply Moray Filigree Solo ArithmeticIntersections Arith Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S}

theorem Pulp.Dawn.distant {p : Pulp W} {g : Rise p.l Unit} {P : Pantry g}
    {I} {U : UFrame I} {d : Deck U}
    {D r c K f j v} {M} {A : Coffer g M} {s}
    (dawn : p.Dawn D r c P K f j v A s d) (frond : Frond D r c p.out p.l)
    {u} (berth : Berth p.t f u d)
    {o : KH.Ribbon p.out S} (clear : P.Clear D r K p.t f j v o) :
    Distant d p.t f j (P.district D v) (P.rate D K) o p.turn s.banner A.mint := by
  have w := dawn.gate.campaign frond.fuel berth v
  have g := frond.gala w (dawn.paid berth)
  refine Distant.changeRibbon ?_ g (frond.gala w (clear.paid berth))
  exact g.cofferEscort dawn.cut
    (fun live pos tier => dawn.wax berth (tier_down tier (by decide)) live pos)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
