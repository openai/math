module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI

/-!
# Twisted two-color addition API
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space Mint

variable {R : Roster} [ReelBase R] {S : Shape R} {a l : ℕ} {q : Eon}
  (Z : Lug S l) (h : q.Valid S a) (i : R.I) (k : l ≤ q.l)

def Lug.ink {α β : Type} [Finite α] [Finite β] (c : β → Option α) :
    (Z.node h i k β).Map (Z.node h i k α) where
  f := Z.swivel (h.fold i c) k k
  map := (Z.swivel_equivariant _ _ _).map
  sub := by
    intro x e
    change ptMap _ (ptMap _ _) ∈ h.band i _ at e
    rw [← ptMap_comp, Z.swivel_map, ptMap_comp] at e
    exact h.fold_band i c e

variable [ChowBM R.k] [Biv (Space R.k)]

variable (R) in
class LugInk : Prop where
  mix {S : Shape R} {a l : ℕ} {q : Eon}
    (Z : Lug S l) (h : q.Valid S a) (i : R.I) (k : l ≤ q.l)
    {c d e : Bool → Option Unit}
    (cd : c false = d false) (ce : c true = e true)
    (dz : d true = none) (ez : e false = none) (x) :
    (Z.ink h i k c).pull x = (Z.ink h i k d).pull x + (Z.ink h i k e).pull x

alias Lug.ink_mix := LugInk.mix

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
