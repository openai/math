module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FrameAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Power
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Multiples

/-!
# Calibrating an axis

A gauge gives us fixed full heat and cold, saturated for pairings
with root heat. Keeping track of saturation lets one account for
translation exactly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Logic.Langlands.Pulse

variable [Scope] [Clock]
variable {S : ∀ [Tick], Static} {A : ∀ [Tick], Alphabet}

structure Gauge (D : ∀ [Tick], Drum A) (C : ∀ [Tick], Climate S) : Prop where
  drum : Drum.Good D
  climate : Often C.Valid

variable {D : ∀ [Tick], Drum A} {C : ∀ [Tick], Climate S}
variable {X Y : ∀ [Tick], Screen S}

/-- Aligned with the axis; `price` is the pairing with heat. -/
structure InTune (D : ∀ [Tick], Drum A) (C : ∀ [Tick], Climate S)
    (x : ∀ [Tick], X.Flag A) (price : HR) : Prop where
  along : Along (X.play (D.full C)) (X.play (D.cold C)) x
  full : dot x (X.play (D.full C)) = price

namespace InTune

variable {x y : ∀ [Tick], X.Flag A} {p q : HR}

lemma cold (h : InTune D C x p) : dot x (X.play (D.cold C)) = -p := by
  linarith only [h.full,h.along.sat]

lemma plus (h : InTune D C x p) (g : InTune D C y q) :
    InTune D C (x+y) (p+q) := by
  refine ⟨h.along.plus g.along,?_⟩
  rw [h.along.plus_dot g.along,h.full,g.full]

lemma center_dot (h : InTune D C x p) (g : InTune D C y q) (a : ℕ) :
    dot (D.center C a x) y = dot x y - a * q := by
  unfold Drum.center
  rw [h.along.symm.dot_shift g.along.symm, g.cold]
  ring

lemma preserve (h : InTune D C x p) (o : Opp (D.full C) (D.cold C))
    {b : ∀ [Tick], Beam X Y} (hy : Often (Y.rank = 1))
    (hb : Preserve (fun x : X.Flag A => b.flag x)) :
    InTune D C (b.flag x) p := by
  refine ⟨hb.along_play hy o h.along, ?_⟩
  rw [← h.full]
  simpa using hb.dot_along (by simpa using o.play hy) h.along

lemma preserve_center (h : InTune D C x p) (o : Opp (D.full C) (D.cold C))
    {b : ∀ [Tick], Beam X Y} (hy : Often (Y.rank = 1))
    (hb : Preserve (fun x : X.Flag A => b.flag x)) (a : ℕ) :
    Hazy (b.flag (D.center C a x)) (D.center C a (b.flag x)) := by
  simpa [Drum.center, Screen.play_scale] using hb.translate_play hy (o.symm.multiple a)
    (by simpa [Screen.play_scale] using h.along.symm.axis_multiple a)

end InTune

namespace Gauge

variable (h : Gauge D C)
include h

lemma full : dot (D.full C) (D.full C) = ink D.f := by
  apply ink_congr; pulse [h.climate] with hc
  exact D.pair_full hc

lemma cold : dot (D.cold C) (D.cold C) = ink D.f := by
  apply ink_congr; pulse [h.climate] with hc
  exact D.pair_cold hc

lemma flip : dot (D.full C) (D.cold C) = -ink D.f := by
  rw [← ink_neg]
  apply ink_congr; pulse [h.climate] with hc
  exact D.pair_flip hc

lemma low : dot (D.low C) (D.low C) = ink D.l := by
  apply ink_congr; pulse [h.climate] with hc
  exact D.pair_low hc

lemma low_full : dot (D.low C) (D.full C) = ink D.l := by
  apply ink_congr; pulse [h.climate] with hc
  exact D.pair_low_full hc

lemma low_cold : dot (D.low C) (D.cold C) = -ink D.l := by
  rw [← ink_neg]
  apply ink_congr; pulse [h.climate] with hc
  exact D.pair_low_cold hc

lemma opp : Opp (D.full C) (D.cold C) := by
  rw [opp_iff,tame_dot,tame_dot,h.full,h.cold,h.flip,moderate_ink]
  exact ⟨h.drum.size,h.drum.size,by ring⟩

lemma rootAlong : Along (D.full C) (D.cold C) (D.low C) := by
  refine ⟨h.opp, ?_, ?_⟩
  · rw [tame_dot,h.low,moderate_ink]
    exact h.drum.size.of_le (by pulse; exact D.l_nonneg) (by pulse; exact D.l_le)
  · rw [h.low_full,h.low_cold,add_neg_cancel]

variable (hx : Often (X.rank = 1))
include hx

lemma root : InTune D C (X.play (D.low C)) (ink D.l) :=
  ⟨h.rootAlong.play hx, by rw [dot_play hx, h.low_full]⟩

lemma root_power : dot (X.play (D.low C)) (X.play (D.low C)) = ink D.l := by
  rw [dot_play hx,h.low]

lemma cold_power : dot (X.play (D.cold C)) (X.play (D.cold C)) = ink D.f := by
  rw [dot_play hx,h.cold]

lemma tune {x : ∀ [Tick], X.Flag A} (ht : Tame x) {p : HR}
    (hf : p ≤ dot x (X.play (D.full C))) (hc : -p ≤ dot x (X.play (D.cold C))) :
    InTune D C x p := by
  have o := h.opp.play hx
  exact ⟨o.along ht (by linarith only [hf,hc]), by linarith only [hf,hc,o.nonpos ht]⟩

lemma center {x : ∀ [Tick], X.Flag A} (a : ℕ)
    (g : InTune D C x (a * ink D.f - ink D.l)) :
    InTune D C (D.center C a x) (-ink D.l) := by
  refine ⟨(g.along.symm.shift_multiple a).symm,?_⟩
  unfold Drum.center
  rw [g.along.symm.dot_shift ((g.along.opp).along_self.symm),
    g.full,dot_play hx,h.flip]
  ring

lemma profile {x : ∀ [Tick], X.Flag A} {a : ℕ} {e : HR}
    (g : ProfileBound D C a x e) :
    InTune D C x (a * ink D.f - ink D.l) :=
  h.tune hx g.tame g.full.ge (by rw [g.cold,neg_sub])

end Gauge

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
