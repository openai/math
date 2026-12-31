module

public import OAI.NumberTheory.Langlands.OC.PrismDuo

/-!
Window comparison on leaf wires requires no rebasing.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.OC.Prism

open ArithmeticIntersections
open scoped Ac

variable {c : ℝ}

lemma Facet.bare_leaf {R S : Arith} (p : Prism R S c)
    (n m : ℕ) (A B : R.Bundle) (w : S.Place) (a b : ℝ)
    (f : Mor ((w.reduce a b) (p.send n A).obj) ((w.reduce a b) (p.send m B).obj)) :
    (leaf p n A).bare (leaf p m B) w a b f = f := by
  have h (n : ℕ) (A : R.Bundle) :
      (leaf p n A).fits.lift = IsoA.refl (p.send n A).obj := by
    apply IsoA.ext
    apply (p.send n A).map_injective (p.send n A)
    exact (leaf p n A).fits.map_lift_hom.trans ((p.send n A).map_aid).symm
  rw [bare,h,h]
  change (w.reduce a b).map (aid _) ≫ₐ f ≫ₐ (w.reduce a b).map (aid _) = _
  rw [AF.map_aid, AF.map_aid,Mor.aid_seq,Mor.seq_aid]

theorem leaf_win_duo
    {s t : Scale} {A B : Base} (p : Prism A.R B.R c)
    (r : Reindex s t c) (k : p.Matches) (d : Realization s A)
    [PathAPI] [WinAPI] [AdeleBoxBound]
    {F : LField} (v : Place F) {X Y : Space t} {M : Mat X Y v.Comp}
    (g : X.grade = Y.grade) (hm : M.AtMost 0)
    (a b a' b' : ℝ) :
    p.Duo (A.place F v) (B.place F v) a b a' b' X.grade Y.grade
      (d.atom (r.space X)) (d.atom (r.space Y))
      (d.win v a b (.leaf (r.space X)) (.leaf (r.space Y)) (r.rows M))
      ((p.realization r k d).win v a' b' (.leaf X) (.leaf Y) M) := by
  let f := (p.realization r k d).win v a' b' (.leaf X) (.leaf Y) M
  have h := Facet.bare_leaf p X.grade Y.grade (d.atom (r.space X)) (d.atom (r.space Y))
    (B.place F v) a' b' f
  exact Eq.mp (congrArg (p.Duo _ _ _ _ _ _ _ _ _ _ _) h)
    (p.win_duo r k d v (.leaf X) (.leaf Y) g hm a b a' b')

end OAI.NumberTheory.Langlands.OC.Prism
