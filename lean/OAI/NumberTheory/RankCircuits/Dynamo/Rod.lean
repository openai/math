/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Test
public import OAI.NumberTheory.RankCircuits.Dynamo.Precision

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.RP
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

@[trop_unfold] abbrev fine := rQ 240
@[trop_unfold] abbrev sharp := rQ 230
@[trop_unfold] abbrev report := rQ 210
@[trop_unfold] abbrev size := rQ 201

variable {A : Arena topS} {V : A.Obj}

abbrev Rod {A : Arena topS} (V : A.Obj) := V.Pt × V.Pt

def mid (X Y : V.Pt) := X.seg Y (1/2)

def center (x : Rod V) := mid x.1 x.2

/-- Signed cross; second endpoint of x to first endpoint of y. -/
def cross (x y : Rod V) :=
  x.2.d y.1 ^ 2 - x.1.d y.1 ^ 2 - x.1.d x.2 ^ 2

@[legal] theorem legal_cross : Legal (@cross A V) := by unfold cross; legal

@[simp] theorem cross_self (x : Rod V) : cross x x = 0 := by
  rw [cross,Pt.d_self,Pt.d_comm]; ring

theorem cn (X Y Z : V.Pt) :
    2*(mid X Y).d Z ^ 2 ≤ X.d Z ^ 2 + Y.d Z ^ 2 - X.d Y ^ 2/2 := by
  unfold mid; cash [X.d_seg_sq Y Z (show (0:𝕜) ≤ 1/2 by norm_num) (by norm_num)]

theorem center_cn (x : Rod V) (Z : V.Pt) :
    2*(center x).d Z ^ 2 ≤ x.1.d Z ^ 2 + x.2.d Z ^ 2 - x.1.d x.2 ^ 2/2 :=
  cn ..

/-- Rods x,y where distance from rod to rod is preserved at
both endpoints and center. -/
structure Aligned (x y : Rod V) : Prop where
  len_bound : x.1.d x.2 ≼ₐ[size] 1
  base_bound : x.1.d y.1 ≼ₐ[size] 1
  len : x.1.d x.2 =ₐ[fine] y.1.d y.2
  base : x.1.d y.1 =ₐ[fine] x.2.d y.2
  same : x.1.d y.1 =ₐ[fine] (center x).d (center y)

namespace Aligned

variable {x y : Rod V} (h : Aligned x y)
include h

theorem symm : Aligned y x where
  len_bound := by trop [h.len_bound,h.len]
  base_bound := by rw [Pt.d_comm]; exact h.base_bound
  len := by trop [h.len]
  base := by rw [Pt.d_comm,Pt.d_comm y.2]; exact h.base
  same := by rw [Pt.d_comm,Pt.d_comm (center y)]; exact h.same

theorem bound : x.2.d y.1 ≼ₐ[size] 1 := by
  trop [h.len_bound,h.base_bound,x.2.d_triangle x.1 y.1,x.2.d_comm x.1]

theorem len_sq : x.1.d x.2 ^ 2 =ₐ[fine] y.1.d y.2 ^ 2 := by
  xtrop [h.len_bound,h.len]

theorem base_sq : x.1.d y.1 ^ 2 =ₐ[fine] x.2.d y.2 ^ 2 := by
  xtrop [h.base_bound,h.base]

theorem same_sq : x.1.d y.1 ^ 2 =ₐ[fine] (center x).d (center y) ^ 2 := by
  xtrop [h.base_bound,h.same]

private theorem tight :
    x.1.d y.2 ^ 2 + x.2.d y.1 ^ 2 =ₐ[fine] 2*x.1.d y.1 ^ 2 + 2*x.1.d x.2 ^ 2 ∧
    2*(center x).d y.1 ^ 2 =ₐ[fine] x.1.d y.1 ^ 2 + x.2.d y.1 ^ 2 - x.1.d x.2 ^ 2/2 ∧
    (center x).d y.1 ^ 2 + (center x).d y.2 ^ 2 =ₐ[fine]
      2*x.1.d y.1 ^ 2 + x.1.d x.2 ^ 2/2 := by
  have c := center_cn y (center x)
  rw [Pt.d_comm,Pt.d_comm y.1,Pt.d_comm y.2] at c
  have u : x.1.d y.2 ^ 2 + x.2.d y.1 ^ 2 ≤
      x.1.d y.1 ^ 2 + x.2.d y.2 ^ 2 + x.1.d x.2 ^ 2 + y.1.d y.2 ^ 2 := by
    cash [x.1.d_quad x.2 y.1 y.2,sq_nonneg (x.1.d x.2 - y.1.d y.2)]
  trop [center_cn x y.1,center_cn x y.2,h.len_sq,h.base_sq,h.same_sq]

theorem diag :
    x.1.d y.2 ^ 2 + x.2.d y.1 ^ 2 =ₐ[fine] 2*x.1.d y.1 ^ 2 + 2*x.1.d x.2 ^ 2 :=
  h.tight.1

theorem skew : cross x y =ₐ[fine] -cross y x := by
  unfold cross
  rw [Pt.d_comm y.2,Pt.d_comm y.1 x.1]
  trop [h.diag,h.len_sq]

theorem cn_tight :
    2*(center x).d y.1 ^ 2 =ₐ[fine] x.1.d y.1 ^ 2 + x.2.d y.1 ^ 2 - x.1.d x.2 ^ 2/2 :=
  h.tight.2.1

theorem center_bound : (center x).d y.1 ≼ₐ[size] 1 := by
  trop [center_cn x y.1,h.base_bound,h.bound]

theorem center_sum :
    y.1.d (center x) ^ 2 + y.2.d (center x) ^ 2 =ₐ[fine]
      2*x.1.d y.1 ^ 2 + x.1.d x.2 ^ 2/2 := by
  rw [Pt.d_comm,Pt.d_comm y.2]
  exact h.tight.2.2

end Aligned
end OAI.NumberTheory.RankCircuits.Dynamo.RP
