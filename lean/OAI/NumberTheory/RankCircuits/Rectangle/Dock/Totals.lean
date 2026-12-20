/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Berth
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Fees
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Debt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

lemma gap_lanes (I : Type) [Finite I] (X Y : P.Lattice) :
    P.gap (lanes I X) (lanes I Y) = Nat.card I * P.gap X Y := by
  rw [gap,gap,P.len_lanes,P.len_lanes,mul_sub]

attribute [lane_reduce] gap_lanes

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

lemma link_room (s a) : z.Link (z.plain (p := p) s) (z.berth s a) := by
  astd; intro c; simp only [lane_reduce]
  exact ((c.room s).link a).lanes _

lemma link_berth (s a b) : z.Link (z.berth (p := p) s a) (z.berth s b) :=
  (z.link_room s a).symm.trans (z.link_room s b)

lemma link_gust (s a) (d : z.Pulse p) :
    z.Link (z.gust d ◃ z.berth s a) (z.berth s a) := by
  astd; intro c; simp only [lane_reduce]
  exact (((c.room s).fee_U.of_link ((c.room s).link a)).pow _).1.lanes _

lemma delta_gust (s a) (d : z.Pulse p) (c) :
    z.delta (z.gust d ◃ z.berth s a) (z.berth s a) c =
      c.height (d c) * z.runs (c.panes s) := by
  astd
  rw [←sub_div,←sub_div,Atlas.len,Atlas.len,←gap]
  simp only [lane_reduce]
  rw [(((c.room s).fee_U.of_link ((c.room s).link a)).pow _).2]
  have hd : (Module.finrank ℚ fld.K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp


lemma delta_ballast (s a e) (c : z.Cell p) :
    z.delta (z.ballast e ◃ z.berth s a) (z.berth s a) c =
      z.fare p e * z.runs (c.panes s) / c.pitch s := by
  astd
  rw [←sub_div,←sub_div,Atlas.len,Atlas.len,←gap]
  simp only [lane_reduce]
  rw [(((c.room s).fee_P.of_link ((c.room s).link a)).zpow _).2,zpow_neg,
    Atlas.Chip.freq,rho]
  have hd : (Module.finrank ℚ fld.K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp

lemma delta_sep (s) (c : z.Cell p) :
    z.delta (z.plain s) (z.berth s .sep) c =
      z.k.diff p / 2 * z.runs (c.panes s) ^ 2 / c.pitch s := by
  astd
  rw [←sub_div,←sub_div,Atlas.len,Atlas.len,←gap]
  simp only [lane_reduce]
  have h : c.P.gap ((c.room s).rack 0) ((c.room s).rack 1) = _ := c.P.gap_sep _ _
  rw [h,zpow_neg,Atlas.Chip.freq,rho]
  have hd : (Module.finrank ℚ fld.K : ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  field_simp
  norm_num

end Params
end OAI.NumberTheory.RankCircuits.Square
