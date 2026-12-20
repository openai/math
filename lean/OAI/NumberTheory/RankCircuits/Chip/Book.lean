module

public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Chip

open Set
open scoped RealInnerProductSpace

variable {X Y : Type}

/-- Tap location and intercept. -/
@[ext] structure Pair (X : Type) where
  site : X
  score : ℝ

namespace Pair

/-- Weakening relation. -/
def Fits (p q : Pair X) : Prop :=
  p.site = q.site ∧ p.score ≤ q.score

def map (f : X → Y) (p : Pair X) : Pair Y := ⟨f p.site, p.score⟩

/-- Affine profile. -/
def profile [NormedAddCommGroup X] [InnerProductSpace ℝ X] (p : Pair X) (k : X) : ℝ :=
  p.score + ⟪p.site,k⟫

end Pair

/-- One row tap and other (lower intercept) taps. -/
@[ext] structure Book (X : Type) where
  row : Pair X
  other : Finset (Pair X)
  strict : ∀ p ∈ other, p.score < row.score

namespace Book

open scoped Classical

def single (p : Pair X) : Book X := ⟨p, ∅, by simp⟩

def pairs (A : Book X) : Finset (Pair X) := insert A.row A.other

theorem pairs_nonempty (A : Book X) : A.pairs.Nonempty :=
  Finset.insert_nonempty ..

def sites (A : Book X) : Set X := Pair.site '' A.pairs

def Fits (A B : Book X) : Prop :=
  ∀ p ∈ A.pairs, ∃ q ∈ B.pairs, p.Fits q

def map (f : X → Y) (A : Book X) : Book Y :=
  ⟨A.row.map f, A.other.image (Pair.map f), by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact A.strict p hp⟩

def profile [NormedAddCommGroup X] [InnerProductSpace ℝ X] (A : Book X) (k : X) : ℝ :=
  A.pairs.sup' A.pairs_nonempty fun p => p.profile k

end Book

end OAI.NumberTheory.RankCircuits.Chip
