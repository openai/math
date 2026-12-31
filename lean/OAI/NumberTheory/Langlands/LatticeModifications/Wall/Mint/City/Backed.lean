module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Coast.Surface
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Tower.Rim

/-! # Backing the exceptional stamp by a vertical stamp -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {A : Type} [Preorder A] {Y : Node.Tower R.k A}
  {σ : Type} (C : City S σ Y)

structure Backed (e : ∀ a, EStamp (Y.obj a).gd) : Prop where
  vertical ⦃a⦄ (i : C.cells a) : ∃ t : EStamp (C.q i).M.gd,
    ((e a).pull (C.win i).map).Same (t.pull (C.q i).M.gdSp) ∧
    ∀ ⦃B⦄ (x : (C.q i).M.space B),
      IsUnit ((C.q i).M.param.val x) → t.ideal.val x = ⊤
  total ⦃a b⦄ ⦃i : C.cells a⦄ ⦃j : C.cells b⦄ (f : C.Move i j) :
    ∃ u : (C.q j).M.Map (C.q i).M, f.ref = u.transplant
  surface ⦃a⦄ (i : C.cells a) : (C.q i).M.Coast
  moorage ⦃a b⦄ (h : a ≤ b) (i : C.cells b) :
    let M := (C.q i).M
    ∃ X : Space R.k, ∃ G : GD X, ∃ (j : (Y.obj b).space ⟶ X) (f : M.space ⟶ X)
      (J : GD.Map (Y.obj b).gd G j) (F : GD.Map M.gd G f) (s : EStamp G),
      Charted X ∧ G.Airy ∧ Flat G.src ∧ J.Cart ∧ ClosedImm j ∧
      Dense (Set.range (ptMap j))ᶜ ∧ s.supp ⊆ Set.range (ptMap j) ∧
      ((e a).pull (Y.step h).map).Same (s.pull J) ∧
      Nonempty (GD.Transform (M.gdSp.trans F) ((C.win i).map.trans J)) ∧
      ptMap f ⁻¹' Set.range (ptMap j) = Set.range (ptMap M.spIncl)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
