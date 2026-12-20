/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Rig
public import OAI.NumberTheory.RankCircuits.Square.STA.Radial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

variable {z : Station}

/-- The raw bundle used in cell transfers. -/
abbrev bronze (k : Setup z) (s : Slot) (x : ℝˢ) := z.slot s x k.base

variable {k : Setup z} {s : Slot} (hs : k.Sail s)
variable {x : ℝˢ} (hx : k.f.Mod x)
include hs hx

/-- W-Mod raw price implies affordability passage and W-Mod rebate. -/
theorem release {U V} {M : z.X s ⟶ₕ z.X s} {c : ℝˢ}
    (u : k.W.Mod ((bronze k s x).d U))
    (v : k.W.Mod ((bronze k s x).d V))
    (b : (bronze k s x).Budget z.u (bronze k s x) M c) (hc : k.W.Mod c) :
    k.W.Mod ((bronze k s x).d (M.pass U V)) ∧
      k.W.Mod ((bronze k s x).rebate (bronze k s x) M U V) := by
  have le : k.W ≤ z.r := by trop only
  have g := (bronze k s x).grade_rebate _ _ U V
    (by trop -triggers only [u,le]) (by trop -triggers only [v,le])
    (b.afford (by trop -triggers only [hc,le]))
  xrtrop -triggers only [g,b,u,v,hc,k.gaps,z.gaps,
    hs.low_upper hx (M.pass U V), hs.low_upper hx (M.stop U V),
    (bronze k s x).rebate_nonneg (bronze k s x) M U V]

theorem slice_release {U} (u : k.W.Mod ((bronze k s x).d U)) (a b : ℝˢ) :
    k.W.Mod ((bronze k s x).d (((z.rad s).slice a b).image U)) ∧
    k.W.Mod ((bronze k s x).rebate (bronze k s x) ((z.rad s).slice a b) U ⊥) := by
  have p := z.slot_rad (s := s) (by trop only [hs]) (x := x) (by trop only [hx]) k.worn_base
  have v : k.W.Mod ((bronze k s x).d ⊥) := by
    rw [Bundle.d_bot]
    rtrop -triggers only
  unfold RadialView.slice
  rw [sub_eq_add_neg]
  simpa only [Hom.pass,sup_bot_eq] using
    hs.release hx u v ((p b).add (p a).neg) (by xtrop only [hs])

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
