module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Smoke

/-!
# Required cash inputs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG Supply PIT Wall Lab _root_.CategoryTheory

variable {r : Wall.Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids} {i : v.Ramp x} {h : v.Linked i o}


namespace Pod

/-- Cashing works uniformly across coefficients. -/
structure Lit (x : Pod S B) (d : ℕ) : Prop extends x.Funded d where
  valid {M : Metal} : M.price.Complete → ∀ f, (x.till M f).Valid d

end Pod

namespace Arena

structure Lit (v : Arena S B) (o : v.Bids) (D : ℕ) : Prop extends v.Funded o D where
  good {M : Metal} : M.price.Complete → ∀ f, (v.stall o M f).Good D

end Arena

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
