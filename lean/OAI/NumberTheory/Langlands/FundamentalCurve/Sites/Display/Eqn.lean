module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Patch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display.Eqn

variable {k : Type} [CommRing k] {D : Display k}
variable (I : ∀ X : D.Test, Ideal X.base.unop)
open CategoryTheory

def Stable : Prop :=
  ∀ ⦃X Y⦄ (f : X ⟶ Y), (I Y).map (coeff (baseMap f)) = I X

open Classical in
/-- Equation from a putative evaluation rule, totalized (⊤ in case of failure). -/
def make : D.Eqn :=
  if h : Stable I then ⟨I, fun f => h f⟩ else ⊤

theorem make_on (h : Stable I) (X) : (make I).on X = I X := by
  rw [make, dite_eq_left h]

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display.Eqn
