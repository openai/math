module

public import OAI.NumberTheory.Langlands.PrismChart
public import OAI.NumberTheory.Langlands.PrismPost
public import OAI.Geometry.Langlands.DilationRecognition

/-!
# Prism of a solar map

Use recognition to identify the cone domain with scores
and build a prism that specializes according to the map.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Geometry.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [Zero X] [LampOK X] [Scannable X]

variable (X) in
lemma isScoreChart_scanLamp :
    IsScoreChart 0 (fun x => (scanLamp X x).toScore) where
  le_iff := (scanLamp X).le_iff_le
  map_base := congrArg Score2.toScore scanLamp_zero
  map_shift x t := congrArg Score2.toScore (scanLamp_shift x t)
  map_sup x y := congrArg Score2.toScore (scanLamp_sup x y)
  map_inf x y := congrArg Score2.toScore (scanLamp_inf x y)
  mass := Lamp.rk_top.symm
  mean := mean_scanLamp
  covers w u := by
    have b : ((Score.ind u).scale w).Bounded := ⟨_, _, Score.range_scale_ind w.property u⟩
    obtain ⟨x, hx⟩ := isRecognition_scanLamp.covers ⟨_, b.l2⟩ b
    exact ⟨x, congrArg Score2.toScore hx⟩

namespace IsSolar

variable {Y : Type*} [Lattice Y] [Ranked Y] [BT Y] {p : Y} {f : X → Y} (h : IsSolar 0 p f)

def prism : Prism (Lamp X) p :=
  (isScoreChart_scanLamp X).prism.post h

lemma prism_sends (x : X) :
    h.prism.Sends (scanLamp X x) (f x) :=
  (((isScoreChart_scanLamp X).sandwich x).post h).sends

lemma prism_rect_of_scan (w : PosReal) (u : Lamp X) {x : X}
    (hx : scanLamp X x = (Score2.ind u).scale w) :
    (h.prism.rect w u).val.val = f x := by
  rw [prism, Prism.rect_post, val_val_win]
  apply congrArg f
  apply (isScoreChart_scanLamp X).injective
  dsimp only
  rw [(isScoreChart_scanLamp X).map_rect]
  exact (congrArg Score2.toScore hx).symm

end OAI.NumberTheory.Langlands.IsSolar
