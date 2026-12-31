module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Gauge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LaneOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hot
import OAI.NumberTheory.Langlands.CAT0ConeTranslation
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelHit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Coarse
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Braid

/-!
# The carrier on a shot

A stroke is in tune with the full thermal axis.
A kept stroke also reads the base with controlled overlap.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Logic.Langlands.Pulse

namespace Stroke

section
variable {L : Mill} {C : Climate L.S} {A : Alphabet} {D : Drum A}
    {s t : Side} {b c : Band}
    {x : Stroke L D s b} (k : x.Kept)
    (hc : C.Valid) (hd : 0 ≤ D.amp)
include k hc hd

lemma tag_low (i : x.pix.pane) :
    pairing (x.tag C i) (D.low C) = x.level + D.l - D.f := by
  obtain ⟨_,_,p⟩ := k i
  unfold tag Drum.low Drum.tag
  rw [Climate.tag_trans, Climate.tag_trans, pairing_run, p.inner hc hd,
    mul_sub,mul_add]
  rfl

lemma tag_low_next [EN.PredictionResults] (i : x.pix.pane)
    (y : Stroke L D t c) (j : y.pix.pane) :
    y.level ≤ pairing (x.tag C i + D.low C) (y.tag C j) := by
  obtain ⟨T,t,p⟩ := k i
  have m : x.tag C i + D.low C = D.tag C (t.trans D.root) + D.full C := by
    unfold tag Drum.low Drum.tag
    rw [Climate.tag_trans,Climate.tag_trans, ← Rack.run_add,
      p.merge hc hd, Rack.run_add, ← Climate.tag_trans]
    rfl
  rw [m,← Score2.coneAdd_eq]
  refine le_trans ?_ (pairing_coneAdd_ge ..)
  rw [pairing_comm (D.full C),tag,D.pair_tag_full hc]
  exact le_add_of_nonneg_left (positive_hot hc _ _ hd hd)

end

variable [Scope] [Clock] {L : ∀ [Tick], Mill}
    {C : ∀ [Tick], Climate L.S}
    {A : ∀ [Tick], Alphabet} {D : ∀ [Tick], Drum A}
    {s : ∀ [Tick], Side} {b : ∀ [Tick], Band}
    (x : ∀ [Tick], Stroke L D s b)

lemma bound_level : ink x.level ≤ ink D.f := by
  apply ink_le; pulse; exact x.level_le

lemma axis (g : Gauge D C) (w : Often L.Works)
    (h : Bench L s b) :
    dot (x.flag C) (x.flag C) = ink x.level ∧ InTune D C (x.flag C) (ink x.level) := by
  have d : dot (x.flag C) (x.flag C) = ink x.level := by
    apply ink_congr; pulse [w,g.climate,h.good] with w hc hb
    simpa using (x.flag_meter w hc hb).power
  refine ⟨d, g.tune (h.rank w) ?_ ?_ ?_⟩
  · rw [tame_dot]
    exact (moderate_ink.mpr g.drum.size).of_le (power_nn _) (d.le.trans (bound_level x))
  · apply ink_le; pulse [w,g.climate,h.good] with w hc hb
    simpa using (x.flag_meter w hc hb).full.ge
  · rw [← ink_neg]
    apply ink_le; pulse [w,g.climate,h.good] with w hc hb
    simpa using (x.flag_meter w hc hb).cold.ge

lemma flag_low (g : Gauge D C) (w : Often L.Works)
    (h : Bench L s b) (k : Often x.Kept) :
    dot (x.flag C) ((L.slot s b).play (D.low C)) = ink x.level + ink D.l - ink D.f := by
  rw [← ink_add, ← ink_sub]
  apply ink_congr
  pulse [k,g.climate,g.drum.amp,h.mass_pos w,w] with k hc hd hx w
  rw [← x.pix.paint_const w.sound.toSlotLaw]
  exact x.pix.at_pitch w.sound.toSlotLaw hx (fun _ => tag_low k hc hd _)

lemma carrier [EN.PredictionResults] {u : ∀ [Tick], Lane}
    (g : Gauge D C) (l : Lock L u)
    {x : ∀ [Tick], Stroke L D u.s u.b} (k : Often x.Kept)
    (y : ∀ [Tick], Stroke L D u.t u.c) :
    dot ((u.left L).flag (x.flag C)) ((u.Z L).play (D.low C)) =
      ink x.level + ink D.l - ink D.f ∧
    ink y.level ≤ dot ((u.left L).flag (x.flag C) + (u.Z L).play (D.low C))
      ((u.right L).flag (y.flag C)) := by
  rw [← flag_low x g l.works l.b k]
  have le : dot ((u.left L).flag (x.flag C))
      ((u.left L).flag ((L.slot u.s u.b).play (D.low C))) ≤
      dot (x.flag C) ((L.slot u.s u.b).play (D.low C)) := by
    rw [flag_low x g l.works l.b k]
    refine le_trans (b := ink (hit u.d (x.flag C) (y.pix.paint L.F (fun _ => D.low C)))) ?_ ?_
    · apply ink_le; pulse [l.works] with w
      simp only [hit, Pixel.paint_const _ w.sound.toSlotLaw, Beam.flag_play, Lane.left, le_refl]
    · apply ge_ink_hit_paint l.works l.on l.area_pos
      intro i _ _
      rw [← ink_add,← ink_sub]
      apply ink_le
      pulse [k,g.climate,g.drum.amp] with k hc hd
      exact (tag_low k hc hd _).le
  have eq := le.antisymm (l.left.le _ _)
  simp only [Beam.flag_play] at eq
  refine ⟨eq, ?_⟩
  have plus := l.left.plus le
  simp only [Beam.flag_play] at plus
  rw [← plus.gsubst_dot (l.right.tame (axis y g l.works l.c).2.along.tame)]
  refine le_trans (b := ink (hit u.d (x.pix.paint L.F (fun i => x.tag C i + D.low C))
    (y.flag C))) ?_ ?_
  · apply le_ink_hit_paint l.works l.on l.area_pos
    intro i j _
    apply ink_le
    pulse [k,g.climate,g.drum.amp] with k hc hd
    exact tag_low_next k hc hd i y j
  · apply ink_le
    pulse [l.works] with w
    rw [Pixel.paint_add _ w.sound.toSlotLaw, Pixel.paint_const _ w.sound.toSlotLaw]
    exact le_rfl

end Stroke
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
