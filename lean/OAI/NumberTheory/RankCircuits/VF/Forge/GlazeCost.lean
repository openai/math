/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.SQ.ND

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena

open NSA Growth

set_option synthInstance.maxSize 4096

namespace Pt

variable {g : Scale} {A : Arena g} {V : A.Obj}

/-- Squared distance cost tilted by trace, to be monotone in the box. -/
def glazeCost (r : g.R) (x y : V.Pt) :=
  y.d x ^ 2 / 2 + 2 * r * y.tr

variable {r : g.R} {x y z : V.Pt}

theorem glazeCost_sort (r : g.R) (x y z : V.Pt) :
    glazeCost r x (y ⊓ z) + glazeCost r x (y ⊔ z) ≤ glazeCost r x y + glazeCost r x z := by
  have h := y.d_sort z x x
  rw [inf_idem,sup_idem] at h
  unfold glazeCost
  cash only [h,y.tr_inf_add_tr_sup z]

theorem glazeCost_mono (a : x.box r) (b : y.box r) (c : z.box r) (h : y ≤ z) :
    glazeCost r x y ≤ glazeCost r x z := by
  have q : glazeCost r (V.const r) y ≤ glazeCost r (V.const r) z := by
    unfold glazeCost
    flat y z using b.1,c.2,h
    cash
  have p := y.d_sort z (V.const r) x
  rw [inf_eq_left.mpr h,sup_eq_right.mpr h,inf_eq_right.mpr a.2,sup_eq_left.mpr a.2] at p
  unfold glazeCost at *
  cash

theorem glazeCost_tr (a : x.box r) (b : y.box r) (c : z.box r) (h : y ≤ z) :
    glazeCost r x z ≤ glazeCost r x y + 4 * r * (z.tr - y.tr) := by
  have q : glazeCost r (V.const (-r)) z ≤
      glazeCost r (V.const (-r)) y + 4 * r * (z.tr - y.tr) := by
    unfold glazeCost
    flat y z using b.1,c.2,h
    cash
  have p := y.d_sort z x (V.const (-r))
  rw [inf_eq_left.mpr h,sup_eq_right.mpr h,inf_eq_right.mpr a.1,sup_eq_left.mpr a.1] at p
  unfold glazeCost at *
  cash

end Pt
end OAI.NumberTheory.RankCircuits.Arena

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Arena

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.Obj} {W : D.Obj} {r : ℝˢ}

/-- Oriented-glaze half penalty in raw flags. -/
def Flag.glazeCost (r : ℝˢ) (X Y : V.Flag) :=
  Y.nd X ^ 2 / 2 + 2 * G.res r * Y.ntr

theorem _root_.OAI.NumberTheory.RankCircuits.HX.CutMap.glazeCost_sort (f : CutMap V W) {X : W.Flag} {Y Z : V.Flag}
    (a : X.box r) (b : Y.box r) (c : Z.box r) (m : G.Mod r) :
    X.glazeCost r (f.map (Y ⊓ Z)) + X.glazeCost r (f.map (Y ⊔ Z)) ≤
      X.glazeCost r (f.map Y) + X.glazeCost r (f.map Z) +
      4 * G.res r * ((f.map (Y ⊔ Z)).ntr - (f.map Y ⊔ f.map Z).ntr) := by
  have inf : f.map (Y ⊓ Z) ≤ f.map Y ⊓ f.map Z :=
    le_inf (f.map_mono inf_le_left) (f.map_mono inf_le_right)
  have sup : f.map Y ⊔ f.map Z ≤ f.map (Y ⊔ Z) :=
    sup_le (f.map_mono le_sup_left) (f.map_mono le_sup_right)
  have h := Pt.glazeCost_mono (a.unitPt m) (Flag.box.unitPt ((b.inf c).map f) m)
    (Flag.box.unitPt ((b.map f).inf (c.map f)) m) (Flag.unitPt_mono inf)
  have i := Pt.glazeCost_tr (a.unitPt m) (Flag.box.unitPt ((b.map f).sup (c.map f)) m)
    (Flag.box.unitPt ((b.sup c).map f) m) (Flag.unitPt_mono sup)
  apply (add_le_add h i).trans
  rw [← add_assoc]
  apply add_le_add _ le_rfl
  rw [Flag.unitPt_inf,Flag.unitPt_sup]
  exact Pt.glazeCost_sort ..

theorem Flag.ntr_sq_sort (X Y : V.Flag) (h : X.ntr = Y.ntr) :
    (X ⊓ Y).ntr ^ 2 + (X ⊔ Y).ntr ^ 2 =
      X.ntr ^ 2 + Y.ntr ^ 2 + X.nd₁ Y ^ 2 / 2 := by
  unfold ntr nd₁ at *
  rw [unitPt_inf,unitPt_sup]
  generalize X.unitPt = x, Y.unitPt = y at *
  have d : x.d₁ y = (x ⊔ y).tr - (x ⊓ y).tr := by flat x y; cash
  rw [d]
  cash only [h,x.tr_inf_add_tr_sup y]

end OAI.NumberTheory.RankCircuits.HX.Obj
