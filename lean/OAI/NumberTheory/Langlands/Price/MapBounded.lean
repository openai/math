module

public import OAI.NumberTheory.Langlands.Price.MassDef
public import OAI.NumberTheory.Langlands.Price.CompareDefs

/-!
# Bounded functors

We typically impose this conjunction to ensure that summits go to
summits and their limits to limits.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory

variable {C D : TriCat.{0}}

/-- Boundedness condition for a functor `F` (typically exact). -/
structure MapBounded (P : Price C) (Q : Price D) (F : C ⥤ D) : Prop where
  phase : ∃ d : ℝ, P.Sends Q F d
  mass : ∃ K : ℝ, ∀ X, Q.mass (F.obj X) ≤ K * P.mass X

end OAI.NumberTheory.Langlands.Price
