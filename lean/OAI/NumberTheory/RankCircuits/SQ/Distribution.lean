/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.ND
public import OAI.NumberTheory.RankCircuits.WFlags.Lift

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag

open Growth NSA Arena
open scoped Classical

set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.Obj} {W : D.Obj}

/-- The normalized single-flag length distributions agree through g. -/
structure SameDistribution (g : Scale) (X : V.Flag) (Y : W.Flag) : Prop where
  scale : g ≤ G
  left : X.Fits g
  right : Y.Fits g
  dim (t) : (X.cut t).dim / V.volumeUnit =ₐ[G.res g.v] (Y.cut t).dim / W.volumeUnit

namespace SameDistribution

variable {X : V.Flag} {Y : W.Flag} (h : SameDistribution g X Y)
include h

theorem symm : SameDistribution g Y X :=
  ⟨h.scale, h.right, h.left, fun t => (h.dim t).symm⟩

theorem unit : V.dim / V.volumeUnit =ₐ[G.res g.v] W.dim / W.volumeUnit := by
  obtain ⟨b, _, _, hx, hy⟩ := h.left.both h.right
  have t := h.dim (-b)
  rwa [hx.low le_rfl, hy.low le_rfl, Sub.dim_top, Sub.dim_top] at t

theorem mass : V.unitView.mass =ₐ[G.res g.v] W.unitView.mass := by
  rw [mass_unitView, mass_unitView]
  exact h.unit

theorem ntr : X.ntr =ₐ[G.res g.v] Y.ntr := by
  rw [ntr_eq, ntr_eq]
  layer t
  by_cases m : g.Mod t
  · right
    refine ⟨?_, by rtrop only [m, h.scale]⟩
    rw [sub_div, sub_div, cut_zero, cut_zero]
    split
    · rw [Sub.dim_top, Sub.dim_top]
      trop -triggers only [h.dim t, h.unit]
    · simpa using h.dim t
  · left
    rw [h.left.far m, h.right.far m]
    simp

theorem nowe_zero_right {a : G.R} (ha : g.Mod a.val) :
    X.nowe 0 a =ₐ[G.res g.v] Y.nowe 0 a := by
  rw [nowe_eq, nowe_eq, owe_eq_val, owe_eq_val]
  layer t
  by_cases m : g.Mod t
  · right
    refine ⟨?_, by rtrop only [m, h.scale]⟩
    rw [cut_zero, cut_zero, cut_shift, cut_shift]
    split
    · simp; trop
    · simpa using h.dim (t-a.val)
  · left
    rw [(h.left.shift ha).far m, (h.right.shift ha).far m]
    simp

theorem nowe_zero_left {a : G.R} (ha : g.Mod a.val) :
    (0 : V.Flag).nowe X a =ₐ[G.res g.v] (0 : W.Flag).nowe Y a := by
  have b : (-a).val = -a.val := Scale.R.val_neg a
  have m : a ≼ₐ[G.res g.v] 1 := by rtrop only [ha, h.scale]
  have p : a * V.unitView.mass =ₐ[G.res g.v] a * W.unitView.mass := by
    have : a * V.unitView.mass - a * W.unitView.mass = a * (V.unitView.mass - W.unitView.mass) :=
      (mul_sub ..).symm
    trop only [h.mass, m, this]
  trop only [h.nowe_zero_right (a := -a) (by rw [b]; exact ha.neg),
    h.ntr, p,
    (0 : V.Flag).unitPt.owe_neg X.unitPt a,
    (0 : W.Flag).unitPt.owe_neg Y.unitPt a,
    ntr_zero (V:=V), ntr_zero (V:=W)]

theorem nnorm_le : X.nnorm ≤ₐ[G.res g.v] Y.nnorm := by
  rw [← nd_zero, ← nd_zero]
  exact nd_le_approx h.scale h.left fits_zero
    (fun _ m _ => (h.nowe_zero_right m).le)
    (fun _ m _ => (h.nowe_zero_left m).le)

theorem nnorm : X.nnorm =ₐ[G.res g.v] Y.nnorm :=
  AlmostLE.antisymm h.nnorm_le h.symm.nnorm_le

end SameDistribution

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
