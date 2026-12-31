module

public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyGrade

/-!
# Chart gear

The *flat* condition ensures that on plain pages the grade piece
is literally the corresponding base wire. Thus the map from the ambient
page here can be written simply by casting the quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust


open Supply
open scoped Ac
variable {K N : Ac.{0}} [Tensor K] [Tensor N]
variable {m : Mill K Badge} {G : TFun K N}

/-- Plain pages are presented on base wires with canonical coordinate map. -/
def Weave.Flat (w : Weave N Badge) (B : Badges) : Prop :=
  ∀ A, A ⊆ B → ∀ i, ArrowEq (w.coord ⟨A,∅⟩ i)
    ((tRUnit (w.b.v A)).inv ≫ₐ w.b.v A ◁ₐ w.r.book.unit)

namespace Chart
variable (g : Chart m G)

/-- Signed gear on a tray. -/
def gear (T : Tray) : Graded N (Token → ℤ) :=
  (T.weaveBook g.weave).grade T.kit.tokens

/-- Map from an ambient base wire (on plain words). -/
def bill (T : Tray) (A : Tokens) :
    Mor (G (m.b.v (T.base A))) ((g.gear T).v (deg A)) := by
  classical
  exact if h : (g.base (T.base A)).v = (g.gear T).v (deg A) then
    castArrow rfl h (g.π (T.base A)) else 0

end Chart
end OAI.NumberTheory.Langlands.LatticeModifications.Dust
