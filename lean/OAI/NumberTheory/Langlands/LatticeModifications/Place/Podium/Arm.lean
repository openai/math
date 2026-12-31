module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Reserve
public import OAI.NumberTheory.Langlands.ThroughOp
public import OAI.NumberTheory.Langlands.AbelOp
public import OAI.NumberTheory.Langlands.OpExact
public import OAI.NumberTheory.Langlands.Cloud.CloudArmor

/-!
# The underlying Podium armor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open ArithmeticShtukas.Showroom EN
variable [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} {p : Nat.Primes}

variable [QLinear B.N]

namespace Podium

variable (d : Podium B)

lemma minusQ : QLinear d.A.op.C := by
  let := d.emb.qLinear_codomain
  let := d.A.qLinear
  exact inferInstanceAs (QLinear d.A.C.op)

abbrev armor := letI := d.minusQ; d.A.op.armor

/-- Defeq turnWire of the low cloud. -/
abbrev wire : TFun B.N.op d.armor.B.N :=
  letI := d.minusQ
  d.emb.op.seq d.A.op.armorInner.incl

end Podium
end OAI.NumberTheory.Langlands.LatticeModifications.Place
