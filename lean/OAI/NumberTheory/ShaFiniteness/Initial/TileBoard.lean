module
public import OAI.NumberTheory.ShaFiniteness.Initial.WarmMaps
public import OAI.NumberTheory.ShaFiniteness.Initial.RisePrice
public import OAI.NumberTheory.ShaFiniteness.Initial.GaugeSlip
public import OAI.NumberTheory.ShaFiniteness.Initial.Rebind.Start

/-!
# Transporting a tile to a board (pre-calibration)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Tile
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Play
variable {u : Port} {s : Stamp} (t : Tile u s) (v : FinPlace u.d.K)

private theorem warm_one : t.warm v 1 = 1 := by
  apply (t.warm_agrees v u.d.rat_one 0 0).unique
  rw [act,t.action.act_one]
  exact ((t.can 0).spec_id v).sync

private theorem cancel (d : ℝ) :
    t.warm v (u.mint v.1 d) * t.warm v (u.mint v.1 (-d)) = 1 := by
  rw [←t.warm_mul v (u.mint_rat _ _) (u.mint_rat _ _), mint, mint, ←map_mul, ←u.d.pow_add,
    add_neg_cancel, u.d.pow_zero, map_one, t.warm_one]

theorem warm_lo (d : ℝ) :
    (t.warm v (u.mint v.1 d)).Sends (t.base v) ((t.base v).down (s.lo v.1 d)) := by
  rcases le_total 0 d with h|h
  · exact (t.warm_onto v h).sends.mono le_rfl (t.span_lat_low v h)
  have z := neg_nonneg.mpr h
  have r : t.base v ≤ (t.spanLat v (-d)).down (s.lo v.1 d) := by
    simpa [Tower.Lat.down_down] using Tower.Lat.down_mono (s.lo v.1 d) (t.span_lat_high v z)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := ((t.warm_onto v z).down (s.lo v.1 d)).lift x (r hx)
  rw [show (t.warm v _) (t.warm v _ y) = y from congrArg (fun f => f y) (t.cancel v d)]
  exact hy

def board : Board u.d u.W s where
  toFace := t.toFace
  toBAction := t.action
  coat := t.coat
  enf := t.enf
  enf_fin := t.near
  hot := t.warm
  sync h w w' v := t.warm_agrees v h w w'
  pow_pos v _ h := (t.warm_onto v h).sends.mono le_rfl (t.span_lat_le v h)
  pow_lo := t.warm_lo

theorem olden : t.board.Olden where
  rank_vert p h := (u.rise_spec t.cold).range h p
  integral h w w' hw := without_expected_type
    (t.link w).integral (t.link w') _ (u.vertical_price s h w w' hw)
  enf_maps h v := t.enf_maps v h
  base_maps h v := t.base_maps v h

theorem footprint (U) :
    (t.deep v).Models (u.z.paint _ _ .sep U) (t.red v (t.cold.cut U)) := by
  intro _ _ a b
  have h := (t.sepLink 0).red v U a b
  rw [u.z.slot_red (M:=.sep) (u.lip_live s) (u.has _) _ u.z.valid_sep] at h
  exact h

def slip : GaugeSlip u.rc s t.toFace t.enf t.action t.warm where
  cold := t.cold
  can := t.hot
  sep := t.deep
  base_can := t.hot_base
  base_sep := t.deep_base
  changeY := t.changeY
  red := t.footprint
  playX _ := rfl
  playY h v := (t.agrees_sep v h.rat (u.flies_sep _ _ h.integralAt)).eq.symm

end OAI.NumberTheory.ShaFiniteness.Init.Tile
