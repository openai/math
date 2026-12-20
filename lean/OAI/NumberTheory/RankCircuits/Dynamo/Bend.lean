module
public import OAI.NumberTheory.RankCircuits.Dynamo.Rod

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.RP
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} {V : A.Obj}

structure Straight (x m y : Rod V) : Prop where
  xy : Aligned x y
  left : Aligned m x
  right : Aligned m y
  flat : m.1.d x.1 ^ 2 + m.1.d y.1 ^ 2 =ₐ[fine] x.1.d y.1 ^ 2/2

namespace Straight

variable {x m y : Rod V} (h : Straight x m y)
include h

theorem diag_mid :
    Close fine (center m) (mid x.1 y.2) ∧ Close fine (center m) (mid x.2 y.1) := by
  refine And.intro (Close.symm ?_) (Close.symm ?_) <;>
    trop [cn x.1 y.2 (center m), cn x.2 y.1 (center m),
      h.left.center_sum,h.right.center_sum,h.xy.diag,h.left.len_sq,h.flat]

end Straight

/-- Two-test flux across the x,y interval. -/
def flux (k l x y : Rod V) :=
  y.2.d k.1 ^ 2 + y.1.d l.1 ^ 2 - x.1.d k.1 ^ 2 - x.2.d l.1 ^ 2

@[legal] theorem legal_flux : Legal (@flux A V) := by unfold flux; legal

theorem flux_self (k l x : Rod V) : flux k l x x = cross x k - cross x l := by
  unfold flux cross
  ring

theorem Straight.bend {k l x m y : Rod V} (h : Straight x m y)
    (a : Aligned m k) (b : Aligned m l) :
    flux k l x m ≤ₐ[fine] flux k l m y := by
  obtain ⟨u,v⟩ := h.diag_mid
  have k1 := u.sq (Close.refl k.1) (by trop [a.center_bound])
  have l1 := v.sq (Close.refl l.1) (by trop [b.center_bound])
  unfold flux
  trop [cn x.1 y.2 k.1,cn x.2 y.1 l.1,a.cn_tight,b.cn_tight,h.xy.diag,h.left.len_sq]

/-- Continuity at endpoints through the coarser scale. -/
theorem flux_small {k l x y : Rod V}
    (h : Aligned x y) (c : Close sharp x.1 y.1)
    (a : Aligned x k) (b : Aligned x l) :
    flux k l x y =ₐ[sharp] flux k l x x ∧
    flux k l x y =ₐ[sharp] flux k l y y := by
  have d : Close sharp x.2 y.2 := by trop [h.base]
  unfold flux
  trop [c.sq (Close.refl l.1) (by trop [b.base_bound]),
    c.sq (Close.refl k.1) (by trop [a.base_bound]),
    d.sq (Close.refl k.1) (by trop [a.bound]),
    d.sq (Close.refl l.1) (by trop [b.bound])]

end OAI.NumberTheory.RankCircuits.Dynamo.RP
