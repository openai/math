module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Payload

/-!
# Interface for the raw product cycle.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Payload

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]

/-- No added fibre. -/
abbrev bare (k : Type) [Field k] [ChowBM k] [Biv (Space k)] : Payload k where
  space := pt k
  dim := 0
  op := Op.unit (pt k)

section

variable {R : Roster} (S : Shape R) [ChowBM R.k] [Biv (Space R.k)] (l : ℕ)

/-- The identity stage at the raw atlas. -/
abbrev bare.here : (bare R.k).Pier S l where
  space := S.atlas l
  gd := S.gd l
  base := 𝟙 _
  actor := GD.refl _
  view := toPt _

lemma bare.valid_here : (here S l).Valid where
  rect := .id_horiz _
  cart := Cup.Cart.refl _

end

end Payload

namespace Payload.Pier

variable {R : Roster} {S : Shape R} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable {l : ℕ} [NeZero l] {P : Payload R.k}

/-- Facts about every pier. -/
structure Facts (Y : P.Pier S l) : Prop where
  pqp : PerfectQP Y.space
  proper : PQPProper Y.base
  dim : DimLE Y.space (S.overhead l + ((S.dim + P.dim : ℕ) : ℤ))
  effective : Y.water.Effective
  eval (hr : Rect Y.base Y.view) :
    ECy.eval (𝟙 _) Y.water = (boxOp hr (S.atlasOp l) P.op).eval (ptClass _)

end Payload.Pier

open Payload

/-- Geometry of raw product cycles, including bare ones. -/
class PierAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)] :
    Prop where
  facts {S : Shape R} {l : ℕ} [NeZero l] {P : Payload R.k} {Y : P.Pier S l}
    (h : Y.Valid) (hp : P.Valid) : Y.Facts
  bare_valid : (bare R.k).Valid
  eval_here (S : Shape R) (l : ℕ) [NeZero l] :
    ECy.eval (𝟙 _) (bare.here S l).water = (S.atlasOp l).eval (ptClass _)

alias Payload.Pier.Valid.facts := PierAPI.facts

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
