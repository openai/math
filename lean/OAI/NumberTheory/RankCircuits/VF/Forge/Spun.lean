/- Ready.spectator restricted to Full for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Spin
public import OAI.NumberTheory.RankCircuits.VF.Forge.Frost
public import OAI.NumberTheory.RankCircuits.SQ.Travel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {s : Slot}
variable [PlaceAPI]

namespace Spin
variable (a : Spin z)

variable {X : Wind z} {Y : Snow z s}

theorem high (x : Sleet X) : X.Hazy gust ((a.onSlot hiSlot).move X) := by
  have e := x.spectator _ a.ok a.paid (a.unitAt z.main.q).1
  rw [← a.hom (by xtrop), Iso.leak_eq_over] at e
  let U := (a.onSlot hiSlot).move X
  have eq : X.d₁ U = 2 * U.over X := by
    rw [Flag.d₁,Flag.over_eq,Flag.over_eq,sup_comm, show U.tr = X.tr by exact Iso.tr_move ..]
    ring
  apply (Flag.Fits.tiny_nd_iff (x.box.fits gust_cap) (Flag.box.fits (x.box.move _) gust_cap)).mpr
  rw [Flag.nd₁_eq,eq,(z.poolCross low0_low).high_unit]
  dsimp only [U]
  xrtrop only [e]

theorem fall_high (l : Low s) (x : Sleet X) :
    ((fall z s).map X).Hazy gust ((a.onPool s).move ((fall z s).map X)) := by
  rw [← a.fall_move l X]
  xrtrop -triggers only [(z.poolCross l).high_dilation.nd_sq X ((a.onSlot hiSlot).move X),
    a.high x, z.pool_highRatio l, pin_gust]

theorem low_cost (l : Low s) (y : Y.box amplitude) :
    lowCost z s ((a.onSlot s).move Y) =ₐ[z.main.G.res gust.v] lowCost z s Y := by
  have m : z.main.u.Mod (z.main.price a.A) := by xtrop only [a.price]
  have h := z.vf.slot_ver_price (s:=s) (by xtrop only [l]) z.main.u.mod_zero z.vf.ready_coat m
  rw [← a.hom (by xtrop only [l])] at h
  have e := h.dg_aut y (by xtrop) (by xtrop)
  have em : gust.Tiny (2*amplitude*(2*z.main.price a.A*s.nu)) := by xtrop only [l,a.tiny]
  have inv : gust.Mod ((z.main.G.res (wickRatio*s.nu)).val)⁻¹ := by xrtrop only [l]
  have v : gust ≤ z.main.u := by xtrop
  unfold lowCost
  have f : (z.vf.body s 0).dg ((a.onSlot s).move Y) =ₐ[z.main.G.res gust.v] (z.vf.body s 0).dg Y := by
    xrtrop -triggers only [e,em,v,edge_v (gust_G z)]
  rw [AlmostEq, ← sub_div, div_eq_mul_inv]
  xrtrop -triggers only [f,inv,edge_v (gust_G z)]

theorem proxy_move (l : Low s) (x : Sleet X) (y : Y.box amplitude) :
    proxy s X ((a.onSlot s).move Y) =ₐ[z.main.G.res gust.v] proxy s X Y := by
  let L := (a.onPool s).move ((rise z s).map Y)
  have fits : L.Fits gust :=
    ((y.fits gust_cap).map (rise z s)).map (a.onPool s).cutMap
  have e := (Flag.Hazy.refl L).ndsq (a.fall_high l x) fits
    ((x.box.fits gust_cap).map (fall z s)) (gust_G z)
  dsimp only [L] at e
  rw [Iso.nd_move] at e
  rw [proxy,proxy,outlook,outlook,a.rise_move l Y,Iso.ntr_move,Iso.ntr_move]
  xtrop -triggers only [e,a.low_cost l y]

/-- Low target symmetry, from the strict sorting gain. -/
theorem low [SQ.Soundness] (y : Frost s X Y) (x : Sleet X) :
    Y.Hazy gust ((a.onSlot s).move Y) := by
  let L := (a.onSlot s).move Y
  have paid : z.vf.PaidFlag s L := (z.vf.paidFlag_ver_iff (by xtrop only [y.low])
    (by xtrop only [a.price]) (a.hom (by xtrop only [y.low])) _).mpr (y.paid x)
  have g : L.On (wheel z) := y.grid.move _
  have e := proxy_sort y.low x.box y.box (wheel_box g) (y.paid x) paid (Iso.ntr_move ..).symm
  have v : proxy s X L =ₐ[z.main.G.res gust.v] proxy s X Y :=
    a.proxy_move y.low x y.box
  change Y.Hazy gust L
  apply ((y.box.fits gust_cap).tiny_nd_iff ((wheel_box g).fits gust_cap)).mpr
  have w : 0 < rwk z ∧ gust.Mod (rwk z).val⁻¹ := by unfold rwk; xrtrop only []
  xrtrop -triggers only [v,e,w,edge_v (gust_G z),edge_v (f_G z),gust_f z,
    y.minimal _ (y.grid.inf g), y.minimal _ (y.grid.sup g)]

end Spin

end OAI.NumberTheory.RankCircuits.VF.Forge
