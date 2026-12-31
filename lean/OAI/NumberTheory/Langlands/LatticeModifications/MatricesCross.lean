module

public import OAI.NumberTheory.Langlands.LatticeModifications.Corr

/-! # Two-letter crossing and its use in-context -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type}
  [BM (Space k)] [Biv (Space k)]

variable (p k n E) in
/-- The pairwise exchange correspondence, defined for steps of rank one.
(No laws on the value outside that range.) -/
class Crossing where
  bare (x y : Step n E) : Corr p k [x,y] [y,x]

variable [Crossing p k n E] (A : List (Step n E)) (x y : Step n E) (B : List (Step n E))

namespace Corr

variable (p k)

def bare : Corr p k [x,y] [y,x] := Crossing.bare x y

/-- Crossing in context. -/
def cross : Corr p k (A ++ x::y::B) (A ++ y::x::B) :=
  left A (right B (bare p k x y))

end Corr
end OAI.NumberTheory.Langlands.LatticeModifications
