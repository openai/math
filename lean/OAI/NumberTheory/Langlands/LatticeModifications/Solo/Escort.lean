module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Coffer
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Frond
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Silver
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Richer

/-!
# Authentication by Silver stamps, through any berth
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open Inspector Supply Moray Filigree Solo ArithmeticIntersections Arith Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  [Serre.Available.{0}]
  {W : Palace S}

/-- Opal and stamps at the Seat, independent of donor specialization. -/
abbrev Silverware.banner {seat : Seat W} {M : Type} (s : Silverware seat M) :
    Banner W.bg S seat.sys :=
  ⟨s.opal, _, s.stamp⟩

theorem Pulp.Silver.escort {p : Pulp W} {g : Rise p.l Unit} {P : Pantry g}
    {D r c K f j v} {M} {A : Coffer g M} {s}
    (silver : p.Silver D r c P K f j v A s) (frond : Frond D r c p.out p.l)
    {I} {U : UFrame I} {d : Deck U} {u} (berth : Berth p.t f u d) :
    Escort d p.t f j (P.district D v) (P.rate D K) (s.opal.visit p.turn)
      p.turn s.banner A.mint :=
  (frond.garnish berth silver.punch).cofferEscort silver.cut
    (fun live pos tier => silver.wax berth (tier_down tier (by decide)) live pos)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
