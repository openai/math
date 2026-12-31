module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive
public import OAI.NumberTheory.Langlands.CubeRotor
public import OAI.NumberTheory.Langlands.ActionA.ModData

/-!
# Meters

Image costs from an evaluation in an abelian category carrying a
scaling module action. This representation lets us use rank calculus
and the rotor Hall theorem within the passive category.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cost

open scoped Ac

variable {N : Ac.{0}} [Tensor N] {X Y Z W : N}

/-- Representation by a (possibly rescaled) abelian evaluation. -/
structure Reading (c : Cost N) where
  C : Ac.{0}
  [abel : Abel C]
  ℓ : Length C ℝ
  eval : AF N C
  rank : ∀ X, c.rank X = ℓ (eval X)
  cost : ∀ {X Y} (f : Mor X Y), c.cost f = ℓ.rk (eval.map f)
  S : ActionA C N
  moduleData : ActionA.ModData (.regular N) S eval
  spec : S.RotorSpec c.rank ℓ

attribute [instance] Reading.abel

structure Meter (c : Cost N) : Prop where
  reads : Nonempty (Reading c)
  rank_unit : c.rank (tUnit N) = 1

def Agree (c : Cost N) (f g : Mor X Y) : Prop := c.cost (f - g) = 0

/-- Pulling along an almost-epi to make an almost-epi. -/
def Pullback (c : Cost N) : Prop :=
  ∀ {X Y Z} (f : Mor X Z) (p : Mor Y Z),
    ∃ (E W : N) (q : Mor W (X ⊗ₒ E)) (g : Mor W (Y ⊗ₒ E)),
      c.rank E = 1 ∧ c.Agree (q ≫ₐ f ▷ₐ E) (g ≫ₐ p ▷ₐ E) ∧ c.deficit q ≤ c.deficit p

structure Workshop (c : Cost N) : Prop extends c.Meter where
  supply : Spigot.Supply c.rank
  pull : c.Pullback

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cost
