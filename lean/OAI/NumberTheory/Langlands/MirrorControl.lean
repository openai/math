module

public import OAI.NumberTheory.Langlands.Fock.Mirror
public import OAI.NumberTheory.Langlands.DG.CellAssoc
import OAI.NumberTheory.Langlands.SliceLift

/-! Touch control for lifted associativity. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.DG.Bia

open Shape

variable {A B C D E F : DGCat.{0}}

theorem inr_lhs (p : Bia A B D) (q : Bia D C F) (x y) :
    ((C.bar.inr (K := A.bar ⋄ₖ B.bar) (x,y)).act (p.lhs q)) =
      q.left (p.obj x y) :=
  (q.box_inr ..).trans (DGCat.Obj.comp_eta _)

theorem inr_rhs (r : Bia B C E) (s : Bia A E F) (x y) :
    ((C.bar.inr (K := A.bar ⋄ₖ B.bar) (x,y)).act (r.rhs s)) =
      (s.left x).comp (r.left y) := by
  have h : (((B.bar ⋄ₖ C.bar).inr (K := A.bar) x).act (s.box A.eta r)) =
      (s.left x).comp r := s.box_inr ..
  rw [rhs, ← Shape.Hom.comp_act, slice3_assoc, Shape.Hom.comp_act, h]
  exact Shape.Hom.act_comp ..

end OAI.NumberTheory.Langlands.DG.Bia

namespace OAI.NumberTheory.Langlands.Fock.Mirror

open _root_.CategoryTheory DG DG.Shape

variable {V : Type} {wire : V → V → Type}
    {A B D : DGCat.{0}} [Stable B] [Stable D]
    {b : Palette wire B} {π : Enh B D} (k : Mirror b π)

theorem control {K : DG.Shape} {t : Touch K} (h : t.PureTest)
    {P Q : Diag (K ⋄ₖ B.bar) B}
    (p : ∀ i, k.gentle ((B.bar.inr (t.v i)).act P))
    (q : ∀ i, k.gentle ((B.bar.inr (t.v i)).act Q)) :
    LiftPair.ControlAt (t.tensor k.steps.touch) π P Q where
  rigid := (h.reduce (fun i j => k.test_up.tight (p i) (q j))).rigid
  detect := (h.reduce (fun i j => by
    rw [Shape.Hom.act_comp, Shape.Hom.act_comp]
    exact k.test_down.tight (k.down (p i)) (k.down (q j)))).rigid.detect
  faithful i j := k.faithful (p i.1) (q j.1) i.2 j.2

variable {E : Ac.{0}} {j : E ⥤ A.Obj}

theorem control_assoc (h : (Touch.ofFunctor j).PureTest)
    {m} (P : Weft j m) {q r s : Bia A B B}
    (hq : ∀ x, k.gentle (q.left (j.obj x)))
    (hr : ∀ x, k.gentle (r.left (j.obj x)))
    (hs : ∀ x, k.gentle (s.left (j.obj x))) :
    LiftPair.ControlAt (((Touch.ofFunctor j).tensor (Touch.ofFunctor j)).tensor k.steps.touch) π
      (P.prod.lhs q) (r.rhs s) := by
  refine k.control (h.tensor h) ?_ ?_
  · rintro ⟨x,y⟩
    exact (P.prod.inr_lhs q (j.obj x) (j.obj y)).symm ▸ k.gentle_iso (hq (m x y))
      (q.table.h.mapIso (P.chart x y).links.iso)
  · rintro ⟨x,y⟩
    exact (r.inr_rhs s (j.obj x) (j.obj y)).symm ▸ k.gentle_comp (hs x) (hr y)

end OAI.NumberTheory.Langlands.Fock.Mirror
