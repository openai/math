module

public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.GField

/-!
# Palette

Local data interface over a finite Galois label group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands
namespace ArithmeticIntersections

/-- Local specializations indexed by finite places. -/
structure Palette (R : Arith) (F : GField) where
  place : FinPlace F → R.Place
  spec (v : FinPlace F) : Arith.Specialization (place v)

namespace Palette

variable {R : Arith} {F : GField} (A : Palette R F)

abbrev reduce (v : FinPlace F) (a b : ℝ) : AF R.C R.C :=
  (A.place v).reduce a b

abbrev sp (v : FinPlace F) (a b : ℝ) (X : R.Bundle) :
    X.Cut → Sb (A.reduce v a b X.obj) :=
  (A.spec v).sp a b X

/-- Use canonical specializations. -/
@[instance_reducible] def canonical (v : FinPlace F → R.Place) : Palette R F :=
  ⟨v, fun w => (v w).canSpec⟩

end Palette

end ArithmeticIntersections

/-- The canonical palette of a Base. -/
@[instance_reducible] def Base.pal (B : Base) (F : GField) : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Palette B.R F :=
  .canonical fun v => B.place F (.finite v)

lemma Base.pal_place (B : Base) (F : GField) (v : FinPlace F) :
    (B.pal F).place v = B.place F (.finite v) := rfl

end OAI.NumberTheory.Langlands
