module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.RingHom.Flat

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


variable (k : Type) [CommRing k]

/-- Affine test bases. -/
abbrev Aff := (CommAlgCat.{0} k)ᵒᵖ

variable {k}

/-- Flat map of affine test bases. -/
abbrev IsFlatMap {S T : Aff k} (f : S ⟶ T) : Prop := f.unop.hom.toRingHom.Flat

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
