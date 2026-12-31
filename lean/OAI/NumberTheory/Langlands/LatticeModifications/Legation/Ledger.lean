module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Table.TimeTable
public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Pack

/-!
# The slim ordinary ledger

Assume shared saturation on some slim face. Then even
at an actual appointment that needs a wider face, one may have
actual records with literally shared horizontal slim bills.
No claim of sharing off those words. And only need the saturation
through a limited calendar.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation

open ArithmeticIntersections Arith Supply Solo Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
  {W : Palace S}

def Pack.Shares {D I : Type} {U : UFrame I} (p : Pack W D) (g : Face) (d : Deck U)
    (m : I → p.seat.script.Plan) (k : D) (n : ((p.donor k).script.theme I).Records) : Prop :=
  ∀ᶠ i in U.f, ∀ w : Sigils, w ⊆ (d.tray i).sigils → w.forget.face ⊆ g →
    p.turn k (m i w) = n.plan i w

variable [VelocityKit.{0}]

def Pack.Slimmed {D : Type} (p : Pack W D) (g : Face) (T : Table) : Prop :=
  T.Hydra p.row g ∧ ∀ k, (p.pulp k).Fits

class Planner (W : Palace S) : Prop where
  stamp {D : Type} [Finite D] [Nonempty D] {I : Type} {U : UFrame I}
    (p : Pack W D) (g) (T : Table) (d : Deck U) :
    p.Slimmed g T → T.Annotates d → d.Under p.face →
    ∃ m, ∀ k, ∃ n, ((p.pulp k).target I).OK d n ∧ p.Shares g d m k n

end OAI.NumberTheory.Langlands.LatticeModifications.Legation
