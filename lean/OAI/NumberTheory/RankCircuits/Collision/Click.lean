/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Unison

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Arena
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}
variable {X Y Z T : V.Flag}

def click (X Y Z : V.Flag) : G.R :=
  (X.nd Y ^ 2 + X.nd Z ^ 2 - Y.nd Z ^ 2) / 2

@[legal] lemma legal_click : Legal (@click G _ C) := by unfold click; legal

lemma click_comm (X Y Z : V.Flag) : click X Y Z = click X Z Y := by
  rw [click,click, Y.nd_comm Z, add_comm]

lemma click_anti (h : Y ≤ X) (k : Z ≤ T) :
    click X Y T ≤ click X Y Z := by
  have p := Flag.unitPt_mono h
  have q := Flag.unitPt_mono k
  have l := Y.unitPt.d_sort X.unitPt T.unitPt Z.unitPt
  rw [inf_eq_left.mpr p,sup_eq_right.mpr p,
      inf_eq_right.mpr q,sup_eq_left.mpr q] at l
  unfold click Flag.nd
  linear_combination l / 2

lemma click_move (i : V ≃ₕ W) (X Y Z) :
    click (i.move X) (i.move Y) (i.move Z) = click X Y Z := by
  simp only [click,i.nd_move]

lemma click_congr {X' Y' Z' : V.Flag}
    (x : Unison X X') (y : Unison Y Y') (z : Unison Z Z')
    (p : Audible Y' X') (q : Audible Z' X') :
    click X Y Z =ₐ[2] click X' Y' Z' := by
  unfold click
  trop +ring only [x.sq y p.symm, x.sq z q.symm, y.sq z (p.trans q.symm)]

structure Below (X Y Ys : V.Flag) : Prop where
  le : Ys ≤ X
  a : Audible Y X
  b : Audible Ys X
  low : ∃ Y', Unison Y Y' ∧ Y' ≤ Ys

lemma click_below {X' Ys Zs : V.Flag}
    (x : Unison X X') (y : Below X Y Ys) (z : Below X' Z Zs) :
    click X Ys Zs ≤ₐ[2] click X Y Z := by
  obtain ⟨Y',p,yp⟩ := y.low
  obtain ⟨Z',q,zq⟩ := z.low
  apply AlmostLE.trans (.of_le (click_anti y.le zq))
  rw [click_comm,click_comm X Y]
  apply (click_congr x (.refl _) (.refl _)
    (q.symm.audible.trans z.a) (y.b.trans x.audible)).le.trans
  apply AlmostLE.trans (.of_le (click_anti (zq.trans z.le) yp))
  exact (click_congr x.symm q.symm p.symm (z.a.trans x.symm.audible) y.a).le


def tilt (d : ℝ) (X : V.Flag) := X.shift (std (-d))

@[legal] lemma legal_tilt (d : ℝ) :
    Legal (fun V => @tilt G _ C V d) := by unfold tilt; legal

lemma Unison.tilt (p : Unison X Y) (d) : Unison (tilt d X) (tilt d Y) :=
  p.shift _

lemma Audible.tilt (p : Audible X Y) (d) : Audible (tilt d X) Y := p.shift_left _ (by trop)

lemma tilt_le {d} (p : X.Nudged Y (std d)) : tilt d X ≤ Y := by
  have n : std (-d) = -std d := by standardize; rfl
  simpa only [tilt,n] using p.shift_le

end OAI.NumberTheory.RankCircuits.Collision
