module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Scene
public import OAI.NumberTheory.Langlands.Panel

/-!
## Rich boards: scenes accompanied by Gaussian panels
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Filter

variable {G V : Type} [Group G]

/-- An incidence scene accompanied by a Gaussian panel. -/
structure Show (b : Board G V) (k : ℕ) (c : ℝ) (n : ℕ) (Ω : Type) where
  C : Ac.{0}
  [abC : Abel C]
  [mC : Measured C]
  [cC : LengthComplete C]
  D : Ac.{0}
  [abD : Abel D]
  [mD : Measured D]
  [cD : LengthComplete D]
  X : C
  scene : Scene b k c n (len C) X
  single : scene.Single
  multi : scene.Multi
  panel : Panel Ω C D

attribute [instance] Show.abC Show.mC Show.abD Show.mD Show.cC Show.cD

/-- Scenes for arbitrary coarse depth, and sufficiently large fine depth;
panel alphabet and rate chosen after depth. -/
def Board.Rich (b : Board G V) : Prop :=
  ∀ k : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
    ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (r : ℝ), 0 < r →
      ∃ s : Show b k c n Ω, s.panel.rate = r

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
