module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bracket

/-! # Crossing in a Bourse -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Rees PIT Peak Supply Lab Wall
open scoped Ac
variable {R : Roster} {S : Shape R} {I : Type} {M : Machine I}
    {x y : Pod S M} {H : Heart} {K : Type}

/-- Starting at a common bracket, overwrite yaws: charge the single side `d`.
The other argument is unused. -/
def strike (a : Bracket x y) (z : x.P.Yaw) (w : y.P.Yaw) (d : Bool) : Bracket x y :=
  { a with
    left := { a.left with yaw := if d then 0 else z }
    right := { a.right with yaw := if d then w else 0 } }

/-- Identity tape: to the (intended bare) common bracket. -/
def foldBack (a : Bracket x y) (z w) (d : Bool) : Lots (strike a z w d) a :=
  fun _ => Mat.id _ _ _

abbrev fare (b : Bourse x y H K) (a : Bracket x y) (j : ℚ) (z w d) (k : K) :=
  b.base.map (foldBack a z w d) ≫ₐ b.beta j k a

/-- The paid images on side `d` (all sub-bins) cover the other side (at this bin). -/
def Crossbar [LE K] (b : Bourse x y H K) (a : Bracket x y) (j : ℚ)
    (z : x.P.Yaw) (w : y.P.Yaw) (d : Bool) (k : K) : Prop :=
  ∀ G, (∀ k' ≤ k, (fare b a j z w d k').range ≤ G) →
    (fare b a j z w (!d) k).range ≤ G

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
