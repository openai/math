module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Box
public import OAI.NumberTheory.Langlands.RankOne

/-! Box product and the trivial cuspidal. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

namespace Fun

open Isobar

/-- Unit for the tensor product; multiplicity pairing as trivial part. -/
structure BoxUnit (F : Type) [Field F] [NumberField F] : Prop where
  unit (I : Isobar F) : I.box (of (UCusp.trivial F)) = I
  adj (I J : Isobar F) :
    I.pairing J = (I.box J.dual).mult (.of (UCusp.trivial F))

end Fun
end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
