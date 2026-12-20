/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Footprint
public import OAI.NumberTheory.RankCircuits.SQ.Wide

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

variable {z : Station} (k : Setup z) (s : Slot)

/-- Low total over fits. -/
def drip (U : (z.X s).Sub) (a b : ℝˢ) : z.G.R :=
  Scale.sum fun i => if k.Catch s i a b then (k.pixel s U i).dim else 0

/-- Low mass, normalized. -/
def kettle (U : (z.X s).Sub) : CellMass z.G :=
  fun a b => drip k s U a b / z.G.res k.len

@[legal] theorem legal_drip : Legal (drip k s) := by unfold drip; legal

@[legal] theorem legal_kettle : Legal (kettle k s) := by
  unfold kettle; legal

theorem drip_super (U) {a b c} (l : s.Cell a b) (r : s.Cell b c) :
    drip k s U a b + drip k s U b c ≤ drip k s U a c := by
  unfold drip
  focus_sum
  intro i
  split_ifs <;> first | cash only [(k.pixel s U i).dim_nonneg] | exfalso; xtrop

theorem kettle_super (U) (f : Scale) :
    (kettle k s U).Super s f := by
  intro a b c l r
  unfold kettle
  have h : 0 ≤ z.G.res k.len := by xrtrop only
  have p := div_le_div_of_nonneg_right (drip_super k s U l r) h
  rw [add_div] at p
  xrtrop -triggers only [p]

theorem kettle_drip (U a b) :
    (kettle k s U a b).val =ₐ[z.G.v] (drip k s U a b).val / k.len := by
  unfold kettle; xrtrop only

theorem drip_full (U) :
    drip k s U s.a s.b = (k.read s U).dim := by
  rw [drip, read_sum]
  focus_sum; intro i
  by_cases h : k.Hit s i
  · rw [ite_eq_left]; xtrop only [Slot.cell_of_le h.low_le]
  · rw [off_dim k h, ite_self]

theorem kettle_full (U) :
    (kettle k s U s.a s.b).val =ₐ[z.G.v] (k.read s U).dim.val / k.len := by
  rw [← drip_full]; exact kettle_drip k s U _ _

theorem drip_distance (U Z a b) :
    |drip k s U a b - k.catchHigh s Z a b| ≤ (k.scan s Z).delta (k.read s U) := by
  rw [gap_sum,drip, catchHigh, abs_le]
  constructor <;> focus_sum <;> intro i
    <;> let V := k.glint s Z i
    <;> let W := k.pixel s U i
    <;> rw [Sub.delta]
    <;> split
    <;> cash only [V.dim_le_add_leak W, W.dim_le_add_leak V, V.leak_nonneg W,W.leak_nonneg V]

variable {k s} (hs : k.Sail s)
include hs

/-- The mass of a projected cut is controlled by the corresponding
cell of low mass, plus rebate and boundary bills. -/
theorem drip_slice {a b} (ab : a ≤ b) (x U) :
    (k.read s (((z.rad s).slice a b).image U)).dim ≤
      drip k s U a b +
      (bronze k s x).rebate (bronze k s x) ((z.rad s).slice a b) U ⊥ +
      (Scale.sum (k.wets s a) + Scale.sum (k.wets s b)) := by
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (k.corr.credit_le ..)) le_rfl)
  rw [read_sum,drip,Correction.credit]
  focus_sum; intro i; exact hs.pixel_slice ab i x U

theorem kettle_density {Z U} (u : k.Depicts s Z U) {a b} (c : s.Cell a b) :
    (kettle k s U a b).val =ₐ[k.f.v] Z.dim.val / k.len * s.nuOn a b := by
  have g := u.gap
  change k.f.Tiny (_ / k.len) at g
  xrtrop only [g,drip_distance k s U Z a b,kettle_drip k s U a b, hs.catch_high u.fixed c]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
