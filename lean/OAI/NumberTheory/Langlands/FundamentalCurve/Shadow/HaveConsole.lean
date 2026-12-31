module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Console
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stable
public import OAI.NumberTheory.Langlands.AcBasic

/-! # Pool construction interface -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

open scoped Ac
variable {k V : Type} [CommRing k] {P : Pool V} {C : Ac.{0}} [Tensor C]
  {label : V → C} {sm : k → (X : C) → Mor X X}

abbrev Console.screen (D : Console P label sm) : Screen label D.model :=
  ⟨D.put⟩

/-- Scalar laws in the category, and tensor cancellation for labels. -/
structure Console.Valid (label : V → C) (sm : k → (X : C) → Mor X X) : Prop where
  one (X) : sm 1 X = Langlands.aid X
  add (a b X) : sm (a + b) X = sm a X + sm b X
  mul (a b X) : sm (a*b) X = sm b X ≫ₐ sm a X
  nat (a) {X Y} (f : Mor X Y) : sm a X ≫ₐ f = f ≫ₐ sm a Y
  tensor (a X Y) : sm a (X ⊗ₒ Y) = sm a X ▷ₐ Y
  faithful (v) : (tRight (label v)).Faithful

/-- Construction theorem, including stability under structural isomorphisms. -/
class HaveConsole : Prop where
  faithful {k V : Type} [CommRing k] {C : Ac.{0}} [Tensor C] (P : Pool V)
    {label : V → C} {sm : k → (X : C) → Mor X X} :
    Console.Valid label sm → (Console.chosen P label sm).Faithful
  stable {k V : Type} [CommRing k] {C : Ac.{0}} [Tensor C] {P : Pool V}
    {label : V → C} {sm : k → (X : C) → Mor X X} (D : Console P label sm) :
    D.Faithful → D.screen.Stable

