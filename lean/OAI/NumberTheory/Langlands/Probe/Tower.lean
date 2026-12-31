module

public import OAI.NumberTheory.Langlands.TriCat

/-!
# Tower of triangle categories; Milnor conditions on morphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Limits TriCat

/-- A sequential inverse system, with given cone. -/
structure Tower (C : TriCat.{0}) where
  D : ℕ → TriCat.{0}
  f (i : ℕ) : D (i+1) ⥤ D i
  r (i : ℕ) : C ⥤ D i
  conn (i : ℕ) (X : C) : (f i).obj ((r (i+1)).obj X) ≅ (r i).obj X
  natural (i : ℕ) {X Y : C} (g : X ⟶ Y) :
    (f i).map ((r (i+1)).map g) ≫ (conn i Y).hom = (conn i X).hom ≫ (r i).map g
  f_exact (i : ℕ) : Exact (f i)
  r_exact (i : ℕ) : Exact (r i)

namespace Tower

variable {C : TriCat.{0}} (T : Tower C)

/-- Restriction to level `i`. -/
abbrev atObj (i : ℕ) (X : C) : T.D i := (T.r i).obj X

/-- Gluing and morphism comparison hypotheses on the cone of a tower.
No statement about enhancements is made by this interface. -/
structure Milnor : Prop where
  glue (A : ∀ i, T.D i) (e : ∀ i, (T.f i).obj (A (i+1)) ≅ A i) :
    ∃ X : C, ∃ d : ∀ i, T.atObj i X ≅ A i, ∀ i,
      (T.f i).map (d (i+1)).hom ≫ (e i).hom = (T.conn i X).hom ≫ (d i).hom
  lift {X Y : C} (g : ∀ i, T.atObj i X ⟶ T.atObj i Y) :
    (∀ i, (T.f i).map (g (i+1)) ≫ (T.conn i Y).hom = (T.conn i X).hom ≫ g i) →
    ∃ u : X ⟶ Y, ∀ i, (T.r i).map u = g i
  detect {X Y : C} :
    (∀ i (W : T.D i), (T.D i).susp (T.atObj i X) W → ∀ f : W ⟶ T.atObj i Y, f = 0) →
    ∀ u : X ⟶ Y, (∀ i, (T.r i).map u = 0) → u = 0

end Tower
end OAI.NumberTheory.Langlands.Probe
