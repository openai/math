module

public import OAI.NumberTheory.Langlands.Port.PortSys
import OAI.NumberTheory.Langlands.Port.PortLatSimilarity
import OAI.NumberTheory.Langlands.ArithPortBasic
import OAI.NumberTheory.Langlands.Port.Joint

/-! # Joint determination of cut and lattice actions -/

public section

namespace OAI.NumberTheory.Langlands.Port

open ArithmeticIntersections Arith

variable {R : Arith}

section
variable {A B C : R.Bundle}
  (p q : BPort (A.tensor B) C)
  (hl : (inl A.inB B.inB).trans p = (inl A.inB B.inB).trans q)
  (hr : (inr A.inB B.inB).trans p = (inr A.inB B.inB).trans q)
  (hc : 0 < C.rank)

include hl hr hc

set_option backward.isDefEq.respectTransparency.types false in
theorem joint_lat {v : R.Place} (x : v.Lat (A.tensor B)) :
    p.lat x = q.lat x := by
  have hb := ((inr A.inB B.inB).trans p).source_pos hc
  have hrk : 0 < (C.tensor B).rank :=
    lt_of_lt_of_eq (mul_pos hc hb) (R.rank_tensor ..).symm
  apply (inl C.inB B.inB).lat_injective hrk
  rw [← lat_trans, ← lat_trans]
  exact congrArg (fun p : BPort (A.tensor B) (C.tensor B) => p.lat x)
    (joint_trans_inl p q hl hr)

theorem joint_cut (X : (A.tensor B).Cut) :
    p.cut X = q.cut X := by
  have hb := ((inr A.inB B.inB).trans p).source_pos hc
  have hrk : 0 < (C.tensor B).rank :=
    lt_of_lt_of_eq (mul_pos hc hb) (R.rank_tensor ..).symm
  apply (inl C.inB B.inB).cut_injective hrk
  erw [← cut_trans, ← cut_trans]
  exact congrArg (fun p : BPort (A.tensor B) (C.tensor B) => p.cut X)
    (joint_trans_inl p q hl hr)

end

theorem joint_sys [LMS.CompletionTheory.{0}] {A B C : Row R.B}
    (p q : Port (A * B).obj C.obj)
    (hl : (inl A.obj B.obj).trans p = (inl A.obj B.obj).trans q)
    (hr : (inr A.obj B.obj).trans p = (inr A.obj B.obj).trans q)
    (v : R.Place) (x : v.system (A * B)) :
    p.sys v x = q.sys v x := by
  induction x using (v.denseRange_pt (A * B)).induction_on with
  | hp => exact isClosed_eq (p.continuous_sys v) (q.continuous_sys v)
  | ih x =>
    rw [sys_pt, sys_pt]
    exact congrArg (Place.Lat.pt (A := C))
      (joint_lat (A := A.bdl) (B := B.bdl) (C := C.bdl) p q hl hr C.rank_pos_bdl x)

end OAI.NumberTheory.Langlands.Port
