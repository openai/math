module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Laser
import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCast
import OAI.NumberTheory.Langlands.LatticeModifications.CloseCanvas

/-! # High packets detect equations -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

open _root_.CategoryTheory Filter

variable
  {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {B : Playbill M D ι} {b : ℕ}
  {Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.reader.heart}

theorem litEq (s : B.Stocked b) (p : B.PrintFrame Y) {i j}
    (f g : (B.studio.shadow Y).obj i ⟶ (B.studio.shadow Y).obj j)
    (h : ∀ᶠ t in B.test.high,
      ((B.test.observe Y.metal.C).map f).app t = ((B.test.observe Y.metal.C).map g).app t) :
    f = g := by
  let := haveCanvasLaw
  let := haveCastLaw
  have c := Test.clean (M := Y.metal) s.rich.resolves
  have l := s.correct.positive (Y := Y)
  exact c.faithful (c.lit l (p.vertex i)) (c.lit l (p.vertex j)) f g h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
