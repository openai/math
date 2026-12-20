/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.GlazeCost
public import OAI.NumberTheory.RankCircuits.VF.Forge.ChargeSort
public import OAI.NumberTheory.RankCircuits.VF.Producer

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {s : Slot}
variable [PlaceAPI]

abbrev Wind (z : Archive) := (z.main.X hiSlot).Flag
abbrev Snow (z : Archive) (s : Slot) := (z.main.X s).Flag

abbrev rise (z : Archive) (s : Slot) := z.main.poolLow s hiSlot
abbrev fall (z : Archive) (s : Slot) := z.main.poolHigh s hiSlot

abbrev rc (z : Archive) := z.main.G.res amplitude
abbrev rwk (z : Archive) := z.main.G.res wickRatio

/-- A modification of the forecast objective, with corrections
by traces and squared trace. -/
def proxy (s : Slot) (X : Wind z) (Y : Snow z s) :=
  outlook z s X Y +
    2 * rc z * (((rise z s).map Y).ntr - Y.ntr) - rwk z * Y.ntr ^ 2

@[legal] theorem legal_proxy (z : Archive) (s) : Legal (proxy (z:=z) s) := by
  unfold proxy; legal

theorem proxy_eq (X : Wind z) (Y : Snow z s) :
    proxy s X Y = lowCost z s Y +
        (((fall z s).map X).glazeCost amplitude ((rise z s).map Y)) -
      2 * rc z * Y.ntr - rwk z * Y.ntr ^ 2 := by
  unfold proxy outlook Flag.glazeCost rise fall rc
  ring

variable {X : Wind z} {Y Z : Snow z s} (l : Low s)
include l

theorem proxy_sort (x : X.box amplitude) (y : Y.box amplitude) (h : Z.box amplitude)
    (y' : z.vf.PaidFlag s Y) (h' : z.vf.PaidFlag s Z) (e : Y.ntr = Z.ntr) :
    proxy s X (Y ⊓ Z) + proxy s X (Y ⊔ Z) + rwk z * (Y.nd₁ Z ^ 2 / 2)
      ≤ₐ[z.main.G.res z.vf.f.v] proxy s X Y + proxy s X Z := by
  have tr : (Y ⊓ Z).ntr + (Y ⊔ Z).ntr = Y.ntr + Z.ntr := by
    simp only [Flag.ntr_eq, ← add_div,Flag.tr_sort]
  simp only [proxy_eq]
  have ch := (z.lReg l).charge_sort y' h'
  have fee := (rise z s).glazeCost_sort (x.map (fall z s)) y h (by trop)
  change lowCost z s (Y ⊓ Z) + lowCost z s (Y ⊔ Z) +
    4 * z.main.G.res amplitude * (((rise z s).map (Y ⊔ Z)).ntr -
      ((rise z s).map Y ⊔ (rise z s).map Z).ntr) ≤ₐ[z.main.G.res z.vf.f.v]
      lowCost z s Y + lowCost z s Z at ch
  xtrop -triggers only [ch,fee,congrArg (2 * rc z * ·) tr,
    congrArg (rwk z * ·) (Flag.ntr_sq_sort Y Z e)]

omit [PlaceAPI] in
theorem rise_ntr (y : Y.Fits gS) :
    ((rise z s).map Y).ntr =ₐ[z.main.G.res gS.v] Y.ntr := by
  rw [Flag.ntr_eq,Flag.ntr_eq,(z.poolCross l).low_unit]
  layer t
  by_cases m : gS.Mod t
  · refine Or.inr ⟨?_, by trop -triggers only [m,edge_v (gS_G z)]⟩
    rw [← (rise z s).map_zero,CutMap.cut_map,CutMap.cut_map,sub_div,sub_div]
    have k (U) : (rise z s U).dim / (z.main.pool s hiSlot).volumeUnit =ₐ[Camp.main.G.res gS.v]
        U.dim / Camp.main.G.res s.mu := z.pool_low_dim l U
    trop -triggers only [k (Y.cut t),k ((0 : Snow z s).cut t)]
  · left
    rw [y.far m,(y.map (rise z s)).far m]
    simp

theorem proxy_close (y : Y.Fits gS) :
    proxy s X Y =ₐ[z.main.G.res gS.v] outlook z s X Y := by
  unfold proxy
  have cap : gS.Mod (rc z).val := by unfold rc; rtrop
  have tiny : gS.Tiny (rwk z).val := by unfold rwk; rtrop
  rtrop -triggers only [cap,tiny,rise_ntr l y,y.ntr,edge_v (gS_G z)]

end OAI.NumberTheory.RankCircuits.VF.Forge
