module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Stitch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Gauge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Steam.Mean
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Assets
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.Gaussian

/-!
# Frame pairs for the loom

An aligned low-high pair yields the single-word estimates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom
open Logic.Langlands.Pulse

section
variable {L : Mill} {A B : Alphabet} {s : Side} {J : Type}

/-- One-word axis in the board. -/
def axis (L : Mill) (D : Drum A) (C : Climate L.S) : Axis L.F.board.toRack A :=
  ⟨L.F.board.play (D.full C),L.F.board.play (D.cold C),L.F.board.play (D.low C)⟩

variable {D : Drum A}

/-- Pair of reels gives a knot. -/
def knot (C : Climate L.S) (R : Reel L D .low J) (S : Reel L D .high J) :
    Knot (axis L D C) := ⟨R.center C,S.z⟩

lemma knot_D (C : Climate L.S) (R : Reel L D .low J) (S : Reel L D .high J) :
    (knot C R S).D = S.center C := by
  simp only [Knot.D,knot,axis,Reel.center,Drum.center,copies,Nat.cast_one]
  congr 1
  symm; exact Score2.toScore_injective (Score.scale_one _)

private lemma mean_texture (w : L.Works) {C : Climate L.S} (hc : C.Valid)
    (T : Texture L D s J) (b : Band) (j : J) :
    (T.flag C b j).mean = 0 := by
  unfold Texture.flag
  rw [Score2.toScore_scale, Score.mean_scale _ (Nat.cast_nonneg _),
    Pixel.mean_paint _ w.sound.toSlotLaw,Finset.sum_eq_zero,mul_zero]
  intro i _
  obtain ⟨_,t,_,e⟩ := T.page b j i
  rw [e C hc,Drum.tag,hc.mean_tag,mul_zero]

private lemma eq_texture (w : L.Works) {C : Climate L.S} (hc : C.Valid) (ha : 0 ≤ D.amp)
    (T : Texture L D s J) (b : Band) (j : J)
    {p q : Port A B} (e : ∀ v, p.get v = q.get v) :
    (L.slot s b).run p (T.flag C b j) = (L.slot s b).run q (T.flag C b j) := by
  have g := w.sound.toSlotLaw
  unfold Texture.flag
  rw [Rack.run_scale,Rack.run_scale,← Pixel.paint_run _ g,← Pixel.paint_run _ g]
  congr 2
  funext i
  obtain ⟨_,t,_,f⟩ := T.page b j i
  rw [f C hc,Drum.tag,← Climate.tag_trans,← Climate.tag_trans]
  apply hc.tag_eq_hot ha
  intro x y
  simp only [Port.get_trans,e]

end

variable [Scope] [Clock] {L : ∀ [Tick], Mill} {A B : ∀ [Tick], Alphabet}
variable {C : ∀ [Tick], Climate L.S} {D : ∀ [Tick], Drum A}
variable {J : Type} [Fintype J] [Nonempty J] {s : Side}
variable {R : ∀ [Tick], Reel L D .low J} {S : ∀ [Tick], Reel L D .high J}

section
variable (w : Often L.Works) (g : Gauge D C)
variable {T : ∀ [Tick], Reel L D s J} {η : HR}
include w g

/-- Hot answers are invariant under changing complements. -/
lemma same (h : Reel.Runs C T) {p q : ∀ [Tick], Port A B}
    (e : Often (∀ v, p.get v = q.get v)) :
    Hazy (L.F.board.run p T.z) (L.F.board.run q T.z) := by
  refine h.steam.port p q (fun i => hazy_of_eq ?_)
  pulse [w,g.climate,g.drum.amp,e] with w c a e
  exact eq_texture w c a T.texture _ _ e

private lemma blank (h : Reel.Runs C T) : Blank T.z := by
  refine ⟨h.steam.tame,h.steam.centered w ?_⟩
  pulse [w,g.climate] with w c
  exact fun _ => mean_texture w c T.texture _ _

variable [FrameAPI]

lemma tuned_z (h : Reel.Framed C T η) :
    InTune D C T.z (copies (Nat.card J) s * ink D.f - ink D.l) :=
  g.profile (works_rank w)
    (FrameAPI.frame g.drum w g.climate _ _ h.ready h.steam h.cal)

lemma tuned_center (h : Reel.Framed C T η) :
    InTune D C (T.center C) (-ink D.l) :=
  g.center (works_rank w) _ (tuned_z w g h)

private lemma blank_center (h : Reel.Framed C T η) : Blank (T.center C) := by
  refine ⟨(tuned_center w g h).along.tame, ?_⟩
  refine Eq.trans ?_ (blank w g h.toRuns).mean
  apply ink_congr; pulse [g.climate] with c
  rw [Reel.center,Drum.center, Score2.toScore_add, Score.mean_add,
    Score2.toScore_scale, Score.mean_scale _ (Nat.cast_nonneg _),
    Screen.mean_play, Drum.cold,c.mean_tag,mul_zero,mul_zero,add_zero]
  all_goals exact (Score2.l2 _).l1

/-- The same-word knot. -/
lemma stitch (hr : Reel.Framed C R η) (hs : Reel.Framed C S η)
    {δ e : HR} (h : Reel.Aligned C R S δ) (hd : 0 ≤ e) (he : 2*δ ≤ e^2) :
    Stitch (ink D.l) e (knot C R S) := by
  have rank := works_rank w
  have n := tuned_center w g hr
  have k := tuned_center w g hs
  have z := tuned_z w g hs
  have de : δ ≤ e^2 := by linarith [sq_nonneg e]
  refine
    { err := hd
      c := blank_center w g hr
      q := blank w g hs.toRuns
      m := ⟨g.opp.two.play rank, ?_⟩
      l := ⟨(g.root rank).along.tame, ?_⟩
      f := ⟨g.opp.one.play rank, ?_⟩
      coarse := g.root_power rank
      boundary := (dot_comm ..).trans (g.root rank).cold
      stroke := n.cold.trans (neg_neg _)
      along := z.along.symm
      cn := sub_le_iff_le_add'.mp ((abs_le.mp h.norm_left).2.trans de)
      dn := by simp only [knot_D]; exact h.norm_right.trans de
      link := ?_
      opp := ?_
      cross := ?_ }
  · rw [← ink_zero]
    apply ink_congr; pulse [g.climate] with c
    exact by simp [axis,Drum.cold,c.mean_tag]
  · rw [← ink_zero]
    apply ink_congr; pulse [g.climate] with c
    exact by simp [axis,Drum.low,Drum.tag,c.mean_tag]
  · rw [← ink_zero]
    apply ink_congr; pulse [g.climate] with c
    exact by simp [axis,Drum.full,c.mean_tag]
  · simp only [knot_D]
    apply le_of_sq_le_sq _ hd
    change gap (R.center C) (S.center C) ^ 2 ≤ _
    rw [n.along.tame.gsq k.along.tame]
    exact h.gap_sq.trans de
  · simp only [knot_D]
    apply le_of_sq_le_sq _ hd
    exact ((k.along.tame.plus (g.root rank).along.tame).gsq tame_zero).trans_le (h.right.trans de)
  · have k' : dot (R.center C) (S.center C) = dot (R.center C) S.z + ink D.l := by
      rw [dot_comm,dot_comm (R.center C) S.z]
      refine (z.center_dot n _).trans ?_
      simp [copies]
    change -e^2 ≤ dot (R.center C) S.z
    linarith only [gap2_eq (R.center C) (S.center C), h.gap_sq, k',
      (abs_le.mp h.norm_left).1, (abs_le.mp h.norm_right).1, he, de]

end
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Loom
