module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Variable

/-!
# Era Stock with width variation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open ArithmeticShtukas
variable {E : Type} [Field E] [NumberField E] {g : Config E}
variable {L : Ac.{0}} [Tensor L]

abbrev Variable.stock (G : GGov g L)
    (v : Variable L G.script Multiplier) : EraStock G :=
  ⟨v.year, fun _ => v.buttons⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
