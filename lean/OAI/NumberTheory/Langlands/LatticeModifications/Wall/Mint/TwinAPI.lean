module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Haven
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Backed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Faces

/-!
# The Twin theorem (interface)

Read an equation of wall defect in EO into an equation of formulas
up to **one global vertical error**. This is stronger than modulo vertical terms
piecewise.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG

universe v

class TwinAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] : Prop where
  twin {S : Shape R} {σ : Type} [Finite σ]
      {A : Type} [Preorder A] {Y : Node.Tower R.k A}
      (C : City.{v} S σ Y) [C.Wealthy]
      {e} (rim : Y.Rim e) (backed : C.Backed e)
      {a} {i : C.cells a} {x y n α β}
      (hx : C.Voucher i x n α) (hy : C.Voucher i y n β)
      (he : Node.Faces (e a) n α β) :
    ∃ b, ∃ j : C.cells b, ∃ f : C.Move i j,
      (C.q j).desk.Cong (f.script x) (f.script y)

alias City.twin := TwinAPI.twin

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
