module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Matin
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film

/-!
# The diary of a film
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands


open scoped Ac
open Cyc ArithmeticShtukas

variable {p : ℕ} [Fact p.Prime]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
  [TensorMeasured (FG C)]
variable {N : Ac.{0}} [Tensor N] {S : WireSys N} {F : TFun N (FB C)}

inductive Song (f : Film p S F) : (Z : FB C) → (K p → Sb (gen C Z)) → Prop
  | genCut {X : N} (x : S.pred X) : Song f (F X) (fun z => f.genCut z x)

def diary (f : Film p S F) : Diary p C :=
  ⟨Song f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
