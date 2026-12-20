module

public import OAI.NumberTheory.RankCircuits.Flags.Curvature

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Polygon


open NSA
open Arena.Pt

variable {g : Scale} {A : Arena g} {V : A.Obj}

def defect (X Y Z : V.Pt) : g.R :=
  ((X.d Y)^2 + (Y.d Z)^2)/2 - (X.d Z)^2/4

section
variable {X Y Z : V.Pt} {ε : g.R} (p : 0 ≤ ε) (h : defect X Y Z ≤ ε^2)
include p h

theorem near_mid : Y.d (X.seg Z (1/2)) ≤ ε := by
  rw [d_comm]
  have cat := X.d_seg_sq Z Y (t:=1/2) (by cash) (by cash)
  rw [d_comm Z Y] at cat
  unfold defect at h
  cash

theorem against (U : V.Pt) :
    (X.d Y)^2 + (Y.d Z)^2 + 2*(Y.d U)^2 ≤
    (X.d U)^2 + (U.d Z)^2 + 4*ε*Y.d U + 2*ε^2 := by
  have k : (Y.d U)^2 ≤ ((X.seg Z (1/2)).d U)^2 + 2*ε*Y.d U := by
    cash only [near_mid p h, Y.d_triangle (X.seg Z (1/2)) U,
      Y.d U - (X.seg Z (1/2)).d U]
  rw [d_comm U Z]
  unfold defect at h
  cash [X.d_seg_sq Z U (t:=1/2) (by cash) (by cash)]


theorem against_edge (U V : V.Pt) :
    ((U.d Y)^2 - (X.d Y)^2 - (X.d U)^2) + (X.d Y)^2 - (U.d V)^2 ≤
    ((V.d Z)^2 - (Y.d Z)^2 - (Y.d V)^2) + 4*ε*Y.d V + 2*ε^2 := by
  have k := against p h V
  cash only [k, X.d_quad U Y V, X.d U - Y.d V]

end

/-- A sufficient criterion: continue through Y linearly, close to Z. -/
theorem of_mid {X Y Z : V.Pt} (U : V.Pt) (hy : Y = X.seg U (1/2)) :
    defect X Y Z ≤ (U.d Z)^2/4 := by
  subst Y; unfold defect
  rw [d_comm X (X.seg ..), d_seg_start _ _ (by cash) (by cash)]
  cash [X.d_seg_sq U Z (t:=1/2) (by cash) (by cash)]

end OAI.NumberTheory.RankCircuits.Polygon
