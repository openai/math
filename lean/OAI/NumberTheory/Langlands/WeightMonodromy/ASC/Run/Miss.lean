module

import OAI.NumberTheory.Langlands.Score.ScoreBounds

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Game
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Sensor
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Bands
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Estimates
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Station
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Layer
import OAI.NumberTheory.Langlands.GaloisReciprocity.LayerHit
import OAI.NumberTheory.Langlands.GaloisReciprocity.PaneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Sensor and cell interactions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open GaloisReciprocity

variable {K : Sky} {S : Static} {I : Type} [Fintype I]
  {F : Surface K S} {P : Palette S K.G I} {E : Engine F P}
  {k : Knobs} {q : I → Nat.Primes}

theorem hit_nonneg {A} {X Y : Shape K} (d : Shot) (x : (F.slot X).Cut A) (y : (F.slot Y).Cut A) :
    0 ≤ F.hit d x y := mul_nonneg (d.area_nonneg ..) (rk_nonneg _)

namespace Ready

variable (h : Ready k E q) (i : I) (s t : ℝ)
include h

/-- Purely static estimate at a matched pair of panels with a miss. -/
private theorem static_miss (g l : K.G) (m : P.Misses i g l k.tiny) :
    let u := depth k.ℓ s (S.run P.corePort (P.x g))
    let v := reading k.r t (P.y i l)
    u.mean * v.mean - k.tiny / k.r ≤ u.pair v := by
  intro u v
  obtain ⟨z, hz, he, ha⟩ := m
  let w := reading k.r t z
  have hv : v.mean = w.mean := reading_mean t h.r.le he
  have hd : dist w v ≤ k.tiny / k.r := by
    rw [dist_comm]
    exact (reading_dist t h.r.le _ _).trans (div_le_div_of_nonneg_right hz h.r.le)
  have hu : dist u 0 ≤ 1 :=
    size_le _ ((depth_range ..).mono (by norm_num) le_rfl) zero_le_one (S.rk_le_one _)
  rw [hv, show u.mean * w.mean = u.pair w from (apart_depth_reading t _ _ _ ha).symm]
  exact sub_le_iff_le_add.mpr ((pair_err u w v).trans
    (add_le_add le_rfl ((mul_le_of_le_one_left dist_nonneg hu).trans hd)))

variable {b c : Plate} [Fintype K.G]

private theorem fuel_rk (pos : 0 < (b.X K .high).mass) (g : K.G) :
    rk ((fuel k F P b).ge s) = (depth k.ℓ s (S.run P.corePort (P.x g))).mean := by
  rw [← run_depth, Rack.mean_run, ← one_mul (depth ..).mean, ← (h.slot.slot_rank _).mpr pos]
  apply split_rk (panels h.slot b .high)
  intro l
  rw [fuel, panel_ge_wind h.slot b _ _ h.l, h.slot.rk_layer _ _ (depth_range ..),
    depth_mean s h.l.le (h.trial.sound.x_law l g)]

private theorem sensor_rk (pos : 0 < (c.X K .low).mass) (l : K.G) :
    rk ((sensor k F P c .low i).ge t) = (reading k.r t (P.y i l)).mean := by
  rw [← one_mul (reading ..).mean, ← (h.slot.slot_rank _).mpr pos]
  apply split_rk (panels h.slot c .low)
  intro g
  have law := h.trial.sound.y_law i
  rw [h.panel_sensor_ge, h.slot.rk_layer _ _ (reading_range ..),
    reading_mean t h.r.le ((law g).trans (law l).symm)]

private theorem hit_miss (bp : 0 < (b.X K .high).mass) (cp : 0 < (c.X K .low).mass)
    {p} (on : (shot p).On (b.X K .high) (c.X K .low))
    (m : ∀ g l, Meets K p g l → P.Misses i g l k.tiny) :
    let D := (fuel k F P b).ge s
    let W := (sensor k F P c .low i).ge t
    (shot p).area (b.X K .high) (c.X K .low) * (rk D * rk W - k.tiny / k.r) ≤
      F.hit (shot p) (P.expand D) W := by
  have panes := (shot p).panes_prod (b.partition K .high) (c.partition K .low)
  dsimp only
  rw [panes.sum, Finset.sum_mul, h.focus.hit_eq on panes]
  refine Finset.sum_le_sum ?_
  rintro ⟨g,l⟩ -
  rcases ((shot p).area_nonneg (b.col .high g) (c.col .low l)).eq_or_lt with e|e
  · rw [← e, zero_mul]
    exact hit_nonneg ..
  rw [h.fuel_rk s bp g, h.sensor_rk i t cp l, Palette.expand, Beam.cut_push, fuel,
    panel_ge_wind h.slot b _ _ h.l, h.panel_sensor_ge, h.slot.push_layer, run_depth,
    h.lens.hit_layer h.slot (panes.onPane on (g,l)) _ _ (depth_range ..) (reading_range ..)]
  exact mul_le_mul_of_nonneg_left (h.static_miss i s t g l (m g l (meets e))) e.le


omit h in
/-- Scalar estimate. If interaction area ≥ m up to ε,
and hits ≥ r per area up to δ, hits ≥ m*r up to ε + m*δ.
No area upper bound needed. -/
private theorem mul_err {m M r ε δ area hits : ℝ}
    (hm : 0 ≤ m) (hM : m ≤ M) (hr : r ≤ 1) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (ha : m - ε ≤ area)
    (h0 : 0 ≤ hits) (hh : area * (r - δ) ≤ hits) :
    m*r - (ε + M*δ) ≤ hits := by
  have h : m * (r-δ) - ε ≤ hits := by
    rcases le_total (r - δ) 0 with h | h
    · exact le_trans (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hm h).trans he)) h0
    · apply le_trans _ ((mul_le_mul_of_nonneg_right ha h).trans hh)
      rw [sub_mul]
      exact sub_le_sub_left (mul_le_of_le_one_right he (by linarith only [hr, hd])) _
  linarith only [h, mul_le_mul_of_nonneg_right hM hd]

theorem cell_send (hb : Cell k b) (hc : Low k c) (cp : 0 < (c.X K .low).mass) :
    let D := (fuel k F P b).ge s
    let W := (sensor k F P c .low i).ge t
    (c.X K .low).mass * (F.len D * rk W) - k.miss ≤
      ∑ p ∈ k.band, F.hit (shot p) (P.expand D) W := by
  intro D W
  obtain ⟨bad, hbad, m⟩ := h.trial.miss i
  rw [h.card] at hbad
  have bp := hb.pos (K := K) h.toTune
  have hr : rk D * rk W ≤ 1 :=
    (mul_le_of_le_one_right (rk_nonneg _) ((F.slot _).rk_le_one W)).trans
      ((F.slot _).rk_le_one D)
  rw [Surface.len, mul_assoc _ (rk D), ← mul_assoc]
  apply mul_err (mul_nonneg cp.le bp.le)
    (mul_le_mul (hc.μ h.toTune) (hb.mass h.toTune) bp.le h.r.le)
    hr h.rect.le (div_nonneg k.tiny_pos.le h.r.le)
    (h.rectangle b c hb.toHigh hc bad hbad)
    (Finset.sum_nonneg fun _ _ => hit_nonneg ..)
  rw [Finset.sum_mul]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (t := bad))
    (fun _ _ _ => hit_nonneg ..))
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hp, hg⟩ := Finset.mem_sdiff.mp hp
  exact h.hit_miss i s t bp cp (h.on hb.toHigh hc hp) (m p hp hg)

end Ready

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
