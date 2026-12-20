/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Book.Quote
public import OAI.NumberTheory.RankCircuits.SQ.Book.Roof

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}
variable [Soundness]

section
omit [Soundness]

theorem c_space (k : Setup z) : k.corr.c * k.space.dim = (z.V k.W.v).dim := by
  have e := k.debt_eq ⊤
  rw [k.debt_top,k.source_top,Sub.dim_top,Sub.dim_top] at e
  exact sub_eq_zero.mp e.symm

theorem c_eq (k : Setup z) : k.corr.c = k.fraction k.W.v := by
  rw [fraction,← k.dim_space,← z.dim_V k.exp_width,← k.c_space]
  have : k.space.dim ≠ 0 := by xrtrop only [k.dim_space]
  field_simp

theorem c_len (k : Setup z) : k.corr.c.val * k.len =ₐ[z.G.v] k.W.v := by
  xrtrop only [k.c_space,k.dim_space,z.dim_V k.exp_width]

theorem c_bounds (k : Setup z) :
    0 < k.corr.c.val ∧ k.W.Tiny k.corr.c.val ∧ k.T.Mod k.corr.c.val⁻¹ := by
  xrtrop only [k.c_len]

variable {Z : k.space.Sub} {C : ℝˢ}

theorem Regular.baseline (r : k.Regular C Z) :
    (k.corr.c * k.sky.d Z).val - C * (k.debt Z).val ≤ₐ[k.W.v]
      (z.sec k.W.v).d (k.source k.W.v Z) := by
  rw [k.c_eq]
  xtrop -triggers only [r.below k.short_W,k.short_W.global Z]

end

variable {s : Slot} {X : (z.X s).Sub} {M : (k.screen s).Sub}

theorem body_cap (k : Setup z) (hs : s.Good k.f) (U) :
    k.f.Mod (max 0 ((k.body s 0).d U).val) := by
  xtrop only [k.body_upper hs k.f.mod_zero U,hs]

theorem bid_close (hs : s.Good k.f) (p : k.Paid s X) (e : k.f.Mod (k.bid s X M)) :
    k.f.Tiny ((M.delta (k.read s X)).val / k.len) := by
  unfold bid at e
  rw [toll_gap] at e
  have t := (k.car hs).cost_gap p
  have a := score_card hs p.safe
  unfold Sub.delta

  xrtrop only [p,a,t,e,k.c_bounds,k.c_len]

theorem Sound.close {hs : s.Good k.f} (h : Sound hs X M) :
    k.f.Tiny ((M.delta (k.read s X)).val / k.len) :=
  bid_close hs h.paid (by xtrop only [h.bid, h.paid])

theorem depicts_bid (hs : s.Good k.f) {Z} (f : k.Fixed Z)
    (p : z.r.Mod ((k.skin s).d X))
    (e : k.f.Mod (k.bid s X (k.scan s Z))) :
    k.Depicts s Z X := by
  have paid : k.Paid s X := by
    xtrop only [bid_upper p (scan_still hs f),e,k.body_cap hs X]
  exact ⟨f,paid,bid_close hs paid e⟩

end OAI.NumberTheory.RankCircuits.SQ.Setup
