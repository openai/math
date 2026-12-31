module

public import OAI.NumberTheory.Langlands.RealizationPalette
public import OAI.NumberTheory.Langlands.Place.Weight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.Base.Regular

/-!
# Palette validity
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

namespace ArithmeticIntersections.Palette

variable {R : Arith} {F : GField}

/-- Validity at a single field. -/
structure Good (A : Palette R F) : Prop where
  coprime : Pairwise fun v w => (A.place v).Coprime (A.place w)
  weight (v : FinPlace F) : (A.place v).weight = (Place.finite v).weight
  spec (v : FinPlace F) : (A.spec v).Good

end ArithmeticIntersections.Palette

/-- Good canonical palette before the ambient theorem.
The specialization condition is automatic in a full arithmetic. -/
theorem Base.Regular.pal_good (B : Base) [B.Regular] (F : GField)
    (hs : ∀ v : B.R.Place, v.canSpec.Good) :
    (B.pal F).Good where
  coprime _ _ h := coprime (B := B) F (fun e => h (Place.finite.inj e))
  weight := fun v => weight F (.finite v)
  spec := fun _ => hs _

end OAI.NumberTheory.Langlands
