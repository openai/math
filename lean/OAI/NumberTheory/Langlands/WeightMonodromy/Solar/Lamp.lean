module

import OAI.NumberTheory.Langlands.Bose.Bridge
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Shoot
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Pack
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Widget
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Calibration
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade.PulseBand
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
import OAI.NumberTheory.Langlands.Tile

/-!
# Left lamp widget

Single blade above the zero polygon, and its tile in a port.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread Bose Tensor _root_.MeasureTheory Filter

variable {R V : Type} [CommRing R]

namespace Blade

variable (b : Blade)

def wick (t : ℝ) := windowLens 0 (t • b.pulse)

def lamp (t : ℝ) : Widget where
  mark := 0
  lens := b.wick t
  credit := t * b.fund

lemma valid_lamp [ChordAPI] {t} (ht : 0 ≤ t) :
    (b.lamp t).Valid (fun z => t * b.pulse z.snd) := by
  have hu := ((b.band (q := 2) le_rfl ht).inBand 0).upgrade
  simp only [Body.zero_apply, zero_add] at hu
  unfold Widget.Valid lamp wick Widget.line
  simpa only [zero_mul] using! hu

def reel (A : Lab finiteKit) (y : A → R) (t : ℝ) (i : Index) :=
  (b.lamp t).draw i.b y

def series (A : Lab finiteKit) (y : A → R) := tickets A (b.reel A y)

variable (A : Lab finiteKit) (y : A → R) (P : Port R)

lemma flash_draw (t : ℝ) (d : ℝ) (j : P.T.Tag) :
    (P.flash A y b t).draw d j = (b.lamp t).raw d (P.tint y j) := by
  have e : pt 0 0 = 0 := rfl
  rw [Port.flash, Thermal.sensorOne_draw]
  simp [labels, window, lamp, wick, Widget.raw, e]
  rfl

lemma flash_fund (t : ℝ) :
    (P.flash A y b t).fund = (b.lamp t).credit := by
  rw [Port.flash, Thermal.sensorOne_fund, width_zero]
  simp [lamp, fund, amount, integral_const_mul, mul_div_assoc]

lemma play (t : ℝ) :
    (b.series A y t).play P = (P.flash A y b t).raw := by
  have v (i : Index) (j : P.T.Tag) :
      P.burn j (pack A i (b.reel A y t i)) =
        (tile A i.n ((P.flash A y b t).draw i.b j)).shift
          (-(i.N * (P.flash A y b t).fund)) := by
    rw [burn_pack, reel, Widget.burn, flash_draw, flash_fund, Widget.draw, tile_shift,
      show (b.lamp t).mark = 0 from rfl, zero_mul, add_zero, mul_neg]
    rfl
  exact Thermal.Raw.ext (funext (fun i => funext (v i))) (funext (fun i => funext (v i)))

lemma play_anchor (t : ℝ) : ((b.series A y t).play P).Anchored := by
  classical
  let s := insert (pt (b.lamp t).mark 0) (b.lamp t).lens.sites.toFinset
  have v (i : Index) (j : P.T.Tag) : (P.burn j (pack A i (b.reel A y t i))).support ⊆ s := by
    rw [burn_pack, reel, Widget.burn]
    exact support_tile (fun z hz => by
      simpa [s] using Widget.support_draw _ _ _ z hz) _
  exact ⟨s, Eventually.of_forall fun i j => ⟨v i j, v i j⟩⟩

lemma play_zero [PolygonAPI] : (b.series A y 0).play P = 0 := by
  rw [play, Port.flash, zero_smul, Thermal.sensorOne_zero, Thermal.body_raw,
    P.T.polygonLaw.zero]

end Blade

namespace Shoot

variable {O : Office R V} {A : Lab finiteKit} {y : A → R} {L : ℝ}
variable (hy : Shoot O A y L)
include hy

lemma abs_le (j) (i : Index) (w : (O j).T.Sample i) (x) :
    ((O j).T.τ i w).abs ((O j).tint y ((O j).T.tag i w) x) ≤ 1 := by
  obtain ⟨q,hq,hf⟩ := hy.slot j
  exact (hf i w).abs_le () x

variable [SensorAPI] [PolygonAPI]

lemma route (b : Blade) : Route O (b.series A y) b.power := by
  have good (j) {t} (ht : 0 ≤ t) : ((O j).flash A y b t).Valid (O j).M := by
    obtain ⟨q,hq,hf⟩ := hy.slot j
    exact (O j).M.sensorLaw.validOne _ hf _ (b.band hq ht)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [Blade.play]
      exact (good j ht).good
    · rw [Ticket.pt, Blade.play]
      exact (good j ht).rank
  · intro t _
    exact b.play_anchor ..
  · intro j t ht
    rw [Ticket.pt, Blade.play]
    exact (good j ht).centered
  · intro j
    rw [Ticket.pt, Blade.play_zero, Model.pt_zero]
  · intro j s t hs ht
    obtain ⟨q,hq,hf⟩ := hy.slot j
    rw [Ticket.pt, Ticket.pt, Blade.play, Blade.play, ← Panel.pt, ← Panel.pt,
      Port.flash, Port.flash, (O j).M.sensorLaw.metricOne _ hf _ _ (b.band hq hs) (b.band hq ht),
      Body.energy_self, mul_zero, zero_add, Blade.excess]
    rfl

end Shoot

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
