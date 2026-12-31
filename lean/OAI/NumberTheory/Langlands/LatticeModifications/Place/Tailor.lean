module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Arm
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry
public import OAI.NumberTheory.Langlands.CloudTurn

/-!
# Issuer-tailor specialization and actor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable {d : Podium B} {p : Nat.Primes}

attribute [local instance] Podium.minusQ

abbrev Size := {x : ℝ // 0 < x}

namespace Podium

variable (d) (v : Size)

abbrev port := (d.armor.port v).pull d.wire

def turn :
    ((d.A.R.port v.property).sys.pull d.emb).op.Emb (d.port v).sys :=
  d.A.armorTurn v d.emb

omit [GenericKit] in
theorem turn_surj : (d.turn v).Surjective :=
  d.A.armorTurn_surjective v d.emb

end Podium

namespace Issuer

variable (t : Issuer d)

/-- Specialization to the armor. -/
def tailor : Tailor t.sys where
  a := d.armor
  wire := d.wire
  seed := d.seed
  test := d.test
  special v := (d.turn v).spec.comp (t.issue (show Size from v).property).op

/-- Shop-costume for this year. -/
abbrev costume (s : g.Shop) := t.tailor.actor s

variable (v : Size)

theorem special_toOp {X : B.N} (p : t.sys.pred X) :
    (t.tailor.special v).sp (t.sys.toOp X p) =
      d.A.turnCut v (Y := d.emb X) ((t.issue v.property).sp p) :=
  d.A.armorTurn_apply v d.emb (X := X) _

end Issuer
end OAI.NumberTheory.Langlands.LatticeModifications.Place
