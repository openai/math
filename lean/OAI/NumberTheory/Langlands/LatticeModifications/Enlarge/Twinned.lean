module

public import OAI.NumberTheory.Langlands.LatticeModifications.Portrait

/-! # Display conditions to match vertex duplicates -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open DG CategoryTheory

variable {G : Graph} {T A : Type*} [Category* T] [Category* A]

/-- Across duplicates, actual edges for identifications — mutually inverse on
display, legitimizing transport even of edges. -/
def Twinned (R : Roll G T A) (r : G.Obj → G.Obj → Prop) : Prop :=
  ∃ step : ∀ {x y}, r x y → G.edge x y,
    (∀ {x y} (h : r x y) (k : r y x) (p : T),
      R.stroke (step h) p ≫ R.stroke (step k) p = 𝟙 _) ∧
    (∀ {x x' y y'} (h : r x x') (k : r y y') (f : G.edge x y),
      ∃ f' : G.edge x' y', ∀ p,
        R.stroke f p ≫ R.stroke (step k) p = R.stroke (step h) p ≫ R.stroke f' p)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
