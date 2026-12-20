module

public import OAI.NumberTheory.RankCircuits.Freeze.Click
import OAI.NumberTheory.RankCircuits.NSA.ShadowPart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth

set_option synthInstance.maxSize 4096


theorem Almost.same {g} {A : Arena g} {V : A.Obj} {v : ℝˢ}
    {J : Loss V} {X Y : V.Pt} (h : Almost v J X Y)
    (u : 2 ≤ v) (b : v ≼ₐ[g.v] 1) (Z : V.Pt) :
    J Y + X.d Y ^ 2 / 2 ≤ₐ[g.res v] J Z + X.d Z ^ 2 / 2 := by
  rtrop only [h Z,u,b]

variable {A : Arena topS} {V : A.Obj}
open Zoom St

private theorem infinitesimal {J : Loss V} {X Y : V.Pt}
    (k : Almost W (topS.res delta • J) X Y) (Z : V.Pt) :
    J Y ≤ₐ[topS.res W] J Z + X.d Y / topS.res delta * X.d Z
      + topS.res delta * X.d Z ^ 2 / 2 := by
  let a := topS.res delta
  have pa : 0 < a := by unfold a; rtrop
  have p : 0 ≤ a^2 := sq_nonneg _
  have q : a^2 ≤ 1 := by unfold a; rtrop
  have h := k.same (by trop) (by trop) (Y.seg Z (a^2))
  rw [Loss.smul_apply,Loss.smul_apply,max_eq_left pa.le] at h
  have d : X.d (Y.seg Z (a^2)) ≤ X.d Y + a^2 * X.d Z := by
    rw [Pt.d_comm,X.d_comm,X.d_comm]
    exact (Y.d_seg Z X p q).trans (by cash only [p,Pt.d_nonneg Y X])
  have r := h.trans (.of_le (add_le_add
    (mul_le_mul_of_nonneg_left (J.convex Y Z p q) pa.le)
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Pt.d_nonneg ..) d _) (by norm_num))))
  xrtrop +zetaDelta only [r]

theorem Almost.slope {J : Loss V} {X Y : V.Pt}
    (k : Almost W (topS.res delta • J) X Y)
    (n : (X.d Y).val ^ 2 / delta^2 ≤ₐ[2] 3)
    (b : (J Y).val =ₐ[2] 1) (Z : V.Pt) (l : X.d Z ≼ 1) :
    1 - topS.ofReal (Real.sqrt 3) * X.d Z ≤ₐ[2] J Z := by
  have p : 0 < Real.sqrt 3 := by positivity
  have e := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  shadow_part topS.R at p
  shadow_part topS.R at e
  have d : X.d Y / topS.res delta ≤ₐ[2] topS.ofReal (Real.sqrt 3) := by
    have v : (X.d Y / topS.res delta)^2 ≤ₐ[2] 3 := by xrtrop only [n]
    have sq := sq_nonneg (X.d Y / topS.res delta - topS.ofReal (Real.sqrt 3))
    xtrop only [v,p,e,sq]
  rtrop only [b,d.mul_right_nonneg (Pt.d_nonneg ..) l, infinitesimal k Z,l]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
