module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DLSections
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DLGalois
public import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Product systems theorems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections


/-- Paper 2, product systems dl:structure, dl:section, dl:compact,
dl:tower, dl:splitting. -/
structure DL {B : Base} [B.Valid] (T : Tower B) : Prop
    extends T.DLStructure, T.DLSections where
  galois (J : Type) [Finite J] : T.DLGalois J

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
