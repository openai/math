module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires

/-!
# Dress a scope up as wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope

open FundamentalCurve

variable {C : Ac.{0}} [Tensor C]

/-- Wires on a scope, with correct ranks. -/
structure Dress (S : Scope C) {G : Ground} (A : Arena G) (k : Type) [Field k] where
  scalar : k → (X : S.cat) → Mor X X
  score : {X Y : S.cat} → Scores A (Mor X Y)
  rank_eq {X Y} (f : S.A X Y) : score.rank f = S.rank f

namespace Dress

variable {S : Scope C} {G : Ground} {A : Arena G} {k : Type} [Field k] (d : S.Dress A k)

@[implicit_reducible]
def W : Wires A k where
  C := S.cat
  scalar := d.scalar
  score := d.score

theorem rank {X Y} (f : S.A X Y) :
    d.W.rank f = S.rank f :=
  d.rank_eq f

theorem size (X) : d.W.size (S.i X) = S.sys.mass X := by
  refine (d.rank (aid (S.i X))).trans ?_
  change (len S.D).rk (aid (S.F X)) = (len S.D).sb (⊤ : Sb (S.F X))
  simp

end Dress

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope
