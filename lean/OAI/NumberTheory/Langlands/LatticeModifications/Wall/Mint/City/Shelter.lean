module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Site
public import OAI.NumberTheory.Langlands.AG.GD.Refuge

/-! # Shelter for the cap -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City S σ T} {i j : C.Site}

/-- Local refuge condition. -/
def Nook (f : C.Road i j) (L : ELine i.Q.gd) (z : j.Q.Pixel) :=
  ∃ s : GD.Refuge (z.map.trans f.ref.map), s.Polar L

inductive Shelter (f : C.Road i j) (L : ELine i.Q.gd) :
    Set j.view.space.Pt → Prop where
  | empty : Shelter f L ∅
  | nook {z} : Nook f L z → Shelter f L z.set
  | union {s t} : Shelter f L s → Shelter f L t → Shelter f L (s ∪ t)

/-- At each window there is a measured line, a refinement and a
cover of the refined cap by finitely many pixels, with the local
refuge condition for the line on each pixel. -/
def Sheltered (C : City S σ T) :=
  ∀ i : C.Site, ∃ L, EPicR.cls L ∈ i.Q.H.range ∧
    ∃ j, ∃ f : C.Road i j, Shelter f L j.view.cap

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
