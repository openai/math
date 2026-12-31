module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
public import OAI.NumberTheory.Langlands.AG.GD.Refuge

/-!
# Good condition on windows

Positive measured lines generate on the cap after sufficient
refinement. Here we give a criterion via polar factorization.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open _root_.CategoryTheory AG Space Counter

namespace Node
variable {k : Type} [Field k] (X : Node k)

@[instance_reducible] def closedCap := X.space.red X.cap

def capIncl := X.gd.restrictMap X.closedCap.ι

end Node

namespace City

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  (C : City S σ T)

def Haven : Prop :=
  ∀ ⦃a⦄ (i : C.cells a) (L : ELine (C.q i).M.special.gd),
    EPicR.cls L ∈ (C.q i).M.special.gd.positive →
    ∃ b, ∃ j : C.cells b, ∃ f : C.Move i j,
      EPicR.cls (L.pull f.ref.map) ∈ (C.q j).M.special.gd.positive ∧
      ∃ s : GD.Refuge ((C.win j).view.capIncl.trans f.ref.map), s.Polar L

/-- Every window has positive actual measured line. -/
def Lights : Prop :=
  ∀ ⦃a⦄ (i : C.cells a), ∃ L : ELine (C.q i).M.special.gd,
    EPicR.cls L ∈ (C.q i).M.special.gd.positive ∧ EPicR.cls L ∈ (C.q i).H.range


class Wealthy : Prop extends C.Flourishes where
  haven : C.Haven
  lights : C.Lights

/-- At every age start with a positive horizontally measured actual line. -/
def Gates : Prop :=
  ∀ a, ∃ i : C.cells a, ∃ L : ELine (C.q i).M.special.gd,
    EPicR.cls L ∈ (C.q i).M.special.gd.positive ∧ EPicR.cls L ∈ (C.q i).L.range

end City
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
