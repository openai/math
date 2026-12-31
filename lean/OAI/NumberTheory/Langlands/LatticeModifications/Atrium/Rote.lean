module

public import OAI.NumberTheory.Langlands.Wires.RunPort
public import OAI.NumberTheory.Langlands.LatticeModifications.AtriumCore
public import OAI.NumberTheory.Langlands.Active.Rote

/-! # Rote admissibility for the actual pods -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open ArithmeticIntersections Arith
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace Atrium
variable (W : Atrium S)

class Practiced : Prop where
  rote (p e) {d : ℝ} (hd : 0 < d) :
    ((W.act p e).A.R.port hd).active.Rote (W.act p e).emb

theorem rote [W.Practiced] (p e) {d : ℝ} (hd : 0 < d) :
    ((W.act p e).A.R.port hd).active.Rote (W.act p e).emb :=
  Practiced.rote p e hd

end Atrium
end OAI.NumberTheory.Langlands.LatticeModifications
