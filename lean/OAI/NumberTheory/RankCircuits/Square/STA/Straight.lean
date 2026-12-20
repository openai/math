/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Curve

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace Curve.Cover

variable {z : Station} {X Y Z : z.C.Obj} {X' Y' Z' : HPrime → z.H.Obj}
  {p : HPrime}

variable {a : Cover z.yard X X'} {b : Cover z.yard Y Y'}

abbrev base (a : Cover z.yard X X') : Back z X a.hot := a.root

/-- Straight lattice. -/
def Straight (a : Cover z.yard X X') : Prop :=
  ∀ ⦃p⦄, z.Has p → (a.way p).lattice = (a.hot p).rollIm (z.B / 2)

namespace Straight

variable (h : a.Straight)
include h

theorem prod (k : b.Straight) : (a.prod b).Straight := by
  intro p hp
  change ((a.way p).prod (b.way p)).lattice = (a.hot p ×ₕ b.hot p).rollIm _
  rw [Portal.lattice_prod,h hp,k hp,Portal.rollIm_prod]

theorem gainAt (hp : z.Has p) (U : X.Sub) : a.gainAt U p = 0 := by
  have hu := a.free_red_doubled hp U
  rw [Cover.gainAt,Portal.cross,h hp,hu.inf_rollIm (a.free_doubled hp),hu.dim_roll]
  have e : max (2*z.B - max (z.B / 2) 0) 0 = 3*z.B / 2 := by cash [Back.B2_pos z]
  change max (2*z.B - max (z.B / 2) 0) 0 * _ - 3*z.B / 2 * _ = 0
  rw [e,sub_self]

theorem gain (U : X.Sub) : a.gain U = 0 := by
  unfold Cover.gain
  rw [Scale.sumOn_congr _ (a.legal_gains U)
    (g:=fun _ => 0) (by legal) (fun p hp => h.gainAt hp U)]
  simp

theorem mark (U : X.Sub) :
    a.label.mark U = z.height (a.base.cold.pull ⊥) - z.height (a.base.cold.pull U) := by
  rw [a.mark_label,h.gain,add_zero]
  rfl

theorem mark_top :
    a.label.mark ⊤ = z.height (a.base.cold.pull ⊥) := by
  rw [h.mark,a.base.flat,sub_zero]

theorem clip_le (U : X.Sub) (q : z.roof.Speed) :
    a.label.clip U q ≤ z.height (a.base.cold.pull ⊥) := by
  obtain ⟨V,hv⟩ := a.label.best U q
  rw [hv.clip,h.mark]
  exact (sub_le_self _ (mul_nonneg q.nonneg (U.delta_nonneg V))).trans
    (sub_le_self _ (z.Q.ht_nonneg ..))

theorem clip_top (q : z.roof.Speed) :
    a.label.clip ⊤ q = z.height (a.base.cold.pull ⊥) :=
  le_antisymm (h.clip_le _ q) (h.mark_top ▸ a.label.mark_le_clip _ q)

theorem vol_le (q : z.roof.Speed) : a.label.vol q ≤ z.height (a.base.cold.pull ⊥) :=
  (sub_le_self _ (a.label.clip_bot_nonneg q)).trans (h.clip_le ⊤ q)

theorem le_vol (U : X.Sub) (q : z.roof.Speed) : a.label.d U q ≤ a.label.vol q := by
  rw [vol,d,d,h.clip_top]
  gcongr
  exact h.clip_le U q

theorem vol_nonneg (q : z.roof.Speed) : 0 ≤ a.label.vol q := by simpa using h.le_vol ⊥ q

theorem loss (U : X.Sub) (q : z.roof.Speed) :
    a.label.vol q - a.label.d U q ≤ z.height (a.base.cold.pull U) := by
  rw [vol,d,d,h.clip_top,sub_sub_sub_cancel_right]
  have e := a.label.mark_le_clip U q
  rw [h.mark] at e
  exact sub_le_comm.mp e

theorem pole_le (k : b.Straight) (f : X ⟶ₕ Y) (q : z.roof.Speed) :
    a.label.pole b.label f q + b.label.vol q ≤ₐ[z.h.v]
      z.height ((a.prod b).base.cold.pull f.graph) := by
  have w := a.label.vol_prod b.label q
  rw [a.prod_label] at w
  rw [pole,a.prod_label]
  rtrop -triggers only [w,(h.prod k).loss f.graph q]

end Straight
end Curve.Cover
end OAI.NumberTheory.RankCircuits.Square
