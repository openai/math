module

public import OAI.NumberTheory.Langlands.Price.Integral

/-! # Split prices -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory

/-- The two sides of every cut are mutually orthogonal. Used for integer
prices to express splitting, i.e. all higher Ext's between phase-zero objects vanish. -/
def OrthoSplit {C : TriCat.{0}} (P : Price C) : Prop :=
  ∀ ⦃p X Y⦄, P.Low p X → P.High p Y → ∀ f : X ⟶ Y, f = 0

end OAI.NumberTheory.Langlands.Price
