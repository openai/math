module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Bond
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Patch.Zoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Treaty
public import OAI.NumberTheory.Langlands.LatticeModifications.Zither.Plans
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare.Jets
public import OAI.NumberTheory.Langlands.AG.Concrete.Concrete

/-!
# Capsule commission

Broker's paid treaty guarantee, but cropped to local offsets mask
receipts rather than assuming globally booked.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Wall Solo ArithmeticShtukas Choreo
open scoped AG.Concrete

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

section

open AG Space in
def Shoots {R : Roster} {T : Wall.Shape R} (f : T.Flare) : Prop :=
  ∀ [Good (pt R.k)], f.Jets

variable {W : Palace S} (P : Stay W)

abbrev uplights (o : Bool → W.bg.Opals S P.seat.sys) (I : Type) (b : Bool) :
    XP.Narrow (P.seat.years I) :=
  fun _ => ((o b).treasury W.shop P.seat.tailor).torch ()

end

def Commission (W : Palace S) (ρ : Reservoir) (D : Daylight S) : Prop :=
  ∀ (P : Stay W)
    (g : Rise P.l Unit)
    (t : Terrain P.l (fun _ => g.y ()))
    (θ : Tune P.l (g.y ()))
    (p : Zither.Plans g t θ)
    (v : Bool → S.FanMap)
    (o : Bool → W.bg.Opals S P.seat.sys),
    P.Scene t θ p.j D →
    p.Harmonious D ρ →
    Shoots p.salon.flare →
    (∀ b, (P.pulp t).Punch D ρ p.pantry p.K (p.P.side b) (p.P.s.slot b) (v b) (o b)) →
    ∀ {I : Type} {U : UFrame I} {d m r C},
      P.Bond t θ p.j U d m r C →
      Lease.PairTreaty (C.focus (p.harp.zoom v)) r
        (P.uplights o I) ((P.vol ^ 2)⁻¹)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
