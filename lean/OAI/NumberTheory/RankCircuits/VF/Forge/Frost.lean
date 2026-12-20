/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic.Convex
public import OAI.NumberTheory.RankCircuits.VF.RichPool
public import OAI.NumberTheory.RankCircuits.WFlags.Rich
public import OAI.NumberTheory.RankCircuits.Rich.Plots
public import OAI.NumberTheory.RankCircuits.Rich.Zip
public import OAI.NumberTheory.RankCircuits.Rich.Stock
public import OAI.NumberTheory.RankCircuits.VF.Forge.Cool
public import OAI.NumberTheory.RankCircuits.Flags.GridCompact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {s : Slot}
variable [PlaceAPI]

/-- Glaze-proxy minimum on sweep mesh. -/
structure Frost (s : Slot) (X : Wind z) (Y : Snow z s) : Prop where
  low : Low s
  grid : Y.On (wheel z)
  minimal (T) : T.On (wheel z) → proxy s X Y ≤ proxy s X T

attribute [local rich_unfold] Flag.nd Flag.unitPt Flag.ntr

theorem exists_frost (l : Low s) {I : NSA.Obj.{0}} [Testable I] (X : I → Wind z) (L : Legal X) :
    ∃ Y : I → Snow z s, Legal Y ∧ ∀ i, Frost s (X i) (Y i) := by
  obtain ⟨Y,ly,y⟩ := Flag.min_on_stock (fun _ => z.main.X s) (fun _ => wheel z)
    (fun i => proxy s (X i)) (hf := by
      intro J u hu x hx
      unfold proxy outlook lowCost rise
      have pos : 0 ≤ z.main.G.res (wickRatio * s.nu) := (z.lReg l).base_pos.le
      have := Station.warm z.main
      have : 0 ≤ rwk z := by unfold rwk; rtrop only
      rich)
  exact ⟨Y,ly,fun i => ⟨l,y.1 i,y.2 i⟩⟩

variable {X : Wind z} {Y : Snow z s}

namespace Frost
variable (y : Frost s X Y)
include y

theorem box : Y.box amplitude := wheel_box y.grid

theorem outlook_mesh {T} (t : T.On (wheel z)) :
    outlook z s X Y ≤ₐ[z.main.G.res gS.v] outlook z s X T := by
  trop -triggers only [y.minimal T t,proxy_close (X:=X) y.low (y.box.fits gS_cap),
    proxy_close (X:=X) y.low ((wheel_box t).fits gS_cap)]

theorem optimal (x : Sleet X) {T} (t : T.box amplitude) :
    outlook z s X Y ≤ₐ[z.main.G.res mist.v] outlook z s X T := by
  obtain ⟨p,h⟩ := cool_low (wheel z) y.low (box_wheel t)
  apply AlmostLE.trans _ (outlook_cool x.box t _ h)
  · rtrop -triggers only [y.outlook_mesh (T.round_on p),edge_v (gS_G z),edge_v (mist_G z),mist_gS]
  · rw [CutMap.map_round]
    exact (wheel_hazy (t.map (rise z s)) p).weaken mist_gust.le

theorem height (x : Sleet X) : lowCost z s Y ≤ z.main.G.res (Q 3000) := by
  have h := y.outlook_mesh (Flag.on_zero (z.vf.zero_mesh (A:=amplitude)))
  have h0 : lowCost z s 0 = 0 := by simp [lowCost]
  rw [outlook,outlook,h0,CutMap.map_zero,Flag.nd_comm 0,Flag.nd_zero] at h
  have b := Flag.box.nnorm (x.box.map (z.main.poolHigh s hiSlot)) (main_cap z) (by trop)
  have n := ((z.main.poolHigh s hiSlot).map X).nnorm_nonneg
  have gap : z.main.G.res amplitude ^ 2 + 1 ≤ z.main.G.res (Q 3000) := by rtrop only
  apply le_trans _ gap
  xtrop -triggers only [h,b,n]

end Frost

variable [SQ.Soundness]

theorem paid_mesh {a : Flank} (r : Region z a) {T} (t : T.On (wheel z))
    (h : r.charge T ≤ z.main.G.res (Q 3000)) : z.vf.PaidFlag r.slot T := by
  apply z.vf.paidFlag_of_mesh r.slot_f (cap_live z) t
  have m : z.vf.f.Mod (r.charge T).val := by
    have b : z.vf.f.Mod (z.main.G.res (Q 3000)).val := by rtrop only
    rtrop -triggers only [b,h,r.forge_floor (wheel_box t)]
  change z.vf.f.Mod (r.body.dg T).val
  unfold Region.charge at m
  rtrop -triggers only [m,r.base_pos,r.base_pin,pin_f z]

theorem Sleet.paid (x : Sleet X) : z.vf.PaidFlag hiSlot X :=
  paid_mesh (z.hReg low0_low) x.grid x.height

theorem Frost.paid (y : Frost s X Y) (x : Sleet X) : z.vf.PaidFlag s Y :=
  paid_mesh (z.lReg y.low) y.grid (y.height x)

end OAI.NumberTheory.RankCircuits.VF.Forge
