/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Berth
public import OAI.NumberTheory.RankCircuits.Rectangle.FlightPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

lemma berth_sep (s) :
    z.berth (p := p) s (Mode.sep.twist (z.sepBill s p)) ≤ z.berth s .canon := by
  rw [berth_twist]
  astd; intro c; simp only [lane_reduce,zpow_natCast]
  by_cases h : c.Lit s
  · change c.P.pp ^ (2*s.m n*clearance fld.K p) ◉ (c.room s).sep ≤ (c.room s).lat
    rw [← Atlas.Chip.room_on h]
    exact c.P.conduct ..
  · rw [(c.room s).top_off (Atlas.Chip.room_off h) ((c.room s).on 0)]
    exact le_top

lemma berth_ratio (s) :
    z.berth (p := p) s (Mode.ratio.twist (z.ratioBill s)) ≤ z.berth s .sep := by
  rw [berth_twist]
  astd; intro c; simp only [lane_reduce,zpow_natCast]
  by_cases h : c.Lit s
  · rw [← Atlas.Chip.room_on h]; exact c.P.ratio_clear ..
  · rw [(c.room s).top_off (Atlas.Chip.room_off h) ((c.room s).on 1)]
    exact le_top

@[internal] def fullBill (s : Slot) (p : HPrime) : ℤˢ :=
  (z.sepBill s p : ℤˢ) + z.ratioBill s


lemma fullBill_ratio (s) :
    z.ballast (z.fullBill s p) ◃ z.berth (p := p) s .ratio ≤ z.plain s := by
  rw [fullBill,ballast_add,Wind.mul,← berth_twist]
  refine ((z.ballast _).mono (z.berth_ratio s)).trans ?_
  rw [← berth_twist]; exact z.berth_sep s

lemma berth_low (s) (a : Mode) :
    z.ballast a.shift ◃ z.plain s ≤ z.berth (p := p) s a := by
  rw [plain,← berth_twist]
  exact z.berth_shape (by simpa using a.shape_min) (by simp) s

lemma berth_high (s) (a : Mode) :
    z.berth (p := p) s a ≤ z.ballast (a.shift - z.fullBill s p) ◃ z.plain s := by
  refine le_trans (z.berth_shape (b := Mode.ratio.twist a.shift) (by simpa using a.shape_max)
    (by simp) s) ?_
  rw [berth_twist,Wind.le_right,←Wind.mul,←ballast_neg,←ballast_add,
    neg_sub,sub_add_cancel]
  exact z.fullBill_ratio s


end Params
end OAI.NumberTheory.RankCircuits.Square
