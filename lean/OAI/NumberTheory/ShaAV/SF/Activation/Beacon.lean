module

public import OAI.NumberTheory.ShaAV.SF.Activation.Compile

/- Modified from ShaFiniteness.Activation.Beacon; see also credits in ShaFiniteness. -/

/-!
# Signal preservation under idle switch
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)

open Jets

def baseFlag (N : ℕ) [NeZero N] (Z : c.Flag) :=
  c.P.route (permV d c.l) (c.work N Z)

lemma idle {w : WorkshopV d (scale c.q)} {J : ArchKitV d.arena}
    {s} {T} (h : SpecsV w J c.l s T) (zero : s.z = 0) (N) [NeZero N] (Z : c.Flag) :
    c.printFlag N T Z = c.baseFlag N Z := by
  apply (isometry_warp (c.P.act T)).injective
  rw [printFlag, warp_unwarp, baseFlag, show T = d.script.gates (permV d c.l)⁻¹ from
    funext (h.idle zero), ← BAction.route, ← c.P.route_mul, inv_mul_cancel, BAction.route_one]

lemma work_move (N : ℕ) [NeZero N] (Z : c.Flag) :
    dist Z (c.work N Z) ≤ √(scale c.q) / u.L := by
  rw [work, dist_comm, dist_cadd_left]
  have k := c.cap_depth N
  have h := dist_mono_left k.1 k.2
  rw [anchor_zero, dist_comm, ← size, dist_comm, ← size, size_anchor,
    abs_of_nonneg (by money), show rate c.Flag = _ from
      (rate_F _).trans c.vol, actSlot_width] at h
  exact h.trans (by money)

variable [PriceTheory] {c} {w : WorkshopV d (scale c.q)} {N : ℕ} [NeZero N]
variable {J : ArchKitV d.arena} {Y Z : c.Flag}

lemma Primer.close_work (h : c.Primer w J N Y Z) :
    dist (clip Y (-C0) C0) (c.work N Z) ≤ √(scale c.q) / u.L^(0.04:ℝ) := by
  refine (dist_triangle _ Z _).trans ?_
  rw [dist_comm _ Z]
  money [h.close, c.work_move N Z]

lemma Primer.signal_base (h : c.Primer w J N Y Z) :
    scale c.q / (u.Y : ℝ)^3 ≤ pair (c.baseFlag N Z) (c.showFlag c.signal) := by
  let x := c.S.meter.f u.base c.l.y
  have r := c.l.y.balanced
  have sc : c.signal = dil (√u.h / √u.g) x := by
    unfold signal x Meter.f
    rw [dil_dil (by positivity) u.base.ratio_pos.le]
    congr 1
    unfold Param.ratio
    have := u.h_pos
    have := u.g_pos
    field_simp
  rw [sc, c.show_dil, pair_dil_right (by positivity)]
  let R := c.P.route (permV d c.l) (clip Y (-C0) C0)
  have sz : size (c.showFlag x) ≤ u.Y * √(scale c.q) := by
    have : size x ^ 2 = u.g / u.h := by
      unfold x
      rw [c.S.meter.size_f_sq _ r, c.S.rate_state, one_mul]
      rfl
    rw [c.size_show, actSlot_width]
    money
  have err : pair R (c.showFlag x) -
      pair (c.baseFlag N Z) (c.showFlag x) ≤ (scale c.q / u.Y) * 0.01 := by
    refine (le_abs_self _).trans ((abs_pair_sub_left ..).trans ?_)
    unfold R
    rw [baseFlag, c.P.dist_route]
    refine (mul_le_mul h.close_work sz (size_nonneg _) (by money)).trans ?_
    money
  have k : (scale c.q / u.Y) * 0.1 ≤ pair R (c.showFlag x) := by
    rw [div_mul_eq_mul_div, ← actSlot_width]
    exact h.correlation
  refine le_trans (b := (√u.h / √u.g) * ((scale c.q / u.Y) * 0.09)) (by money) ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [err,k]) (by positivity)

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
