module

import OAI.NumberTheory.Langlands.CAT0ConeTranslation
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hot
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Multiples
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Feed
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelHit

/-!
# Sending a reel across

Reduce to feed/wave using an ink threshold.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse UFrame

section
variable {L : Mill} {C : Climate L.S}
  {A B E : Alphabet} {D : Drum A} {D' : Drum B}
  {J : Type} {s : Side} {b c : Band} [EN.PredictionResults]

private lemma bonus_step (T : Texture L D s J)
    (y : Stroke L D' s.flip c) (j : J)
    (i : (T.pix b).pane) (k : y.pix.pane)
    (p : Port A E) (q : Port B E)
    (hc : C.Valid) (ha : 0 ≤ D.amp) (hb : 0 ≤ D'.amp) :
    let v := L.S.run p ((T.stroke b j).tag C i)
    let w := L.S.run q (y.tag C k)
    0 ≤ pairing v w ∧ pairing v w ≤ pairing (L.S.run p (T.tag C b j i)) w := by
  simp only [Texture.tag, Stroke.tag, Drum.tag, ←Climate.tag_trans]
  refine ⟨positive_hot hc _ _ ha hb,?_⟩
  split
  · rw [Rack.run_add, ← Score2.coneAdd_eq]
    refine le_trans ?_ (pairing_coneAdd_ge ..)
    simp only [Drum.extra, Drum.tag, ← Climate.tag_trans]
    exact le_add_of_nonneg_right (positive_hot hc _ _ ha hb)
  · simp [← Climate.tag_trans]

omit [EN.PredictionResults] in
private lemma plain (T : Texture L D .high J) (j : J) :
    T.flag C b j = ((T.stroke b j).flag C).scale (Nat.card J) := by
  have eq : T.tag C b j = (T.stroke b j).tag C := by
    funext; simp [Texture.tag, Texture.Plus]
  rw [Texture.flag,eq]
  rfl

end

variable [Scope] [Clock]

lemma error_double {e : HR} (he : 0 ≤ e) : trim base e ≤ 2*e := by
  by_contra! h
  have m := trim_mono base h.le
  rw [two_mul,map_add,trim_trim] at m
  linarith

private structure Bar (x : HR) (t : ∀ [Tick], ℝ) : Prop where
  cost : Moderate base (glim t)
  le : ∀ z : ∀ [Tick], ℝ, 0 ≤ ink z → x ≤ ink z → ink t ≤ ink z

private lemma bar {x : ∀ [Tick], ℝ} (hx : 0 ≤ glim x) (mx : Moderate base (glim x))
    {e : HR} (he : 0 ≤ e) :
    ∃ t : ∀ [Tick], ℝ, ink x - 2*e ≤ ink t ∧ Bar (ink x - e) t := by
  refine ⟨max (x - grep e) 0, ?_, ?_, ?_⟩
  · rw [ink_max,ink_sub,show ink (grep e) = trim base e by rw [ink,glim_grep]]
    exact le_max_of_le_left (sub_le_sub_left (error_double he) _)
  · rw [glim_max,glim_sub,glim_grep,glim_zero]
    exact mx.of_le (le_max_right ..) (max_le (sub_le_self _ he) hx)
  · intro z hz h
    rw [ink_max, ink_sub, ink_zero]
    refine max_le ?_ hz
    unfold ink at *
    rw [glim_grep]
    simpa only [map_sub,trim_trim] using trim_mono base h

variable {L : ∀ [Tick], Mill}
variable (w : Often L.Works)
    {C : ∀ [Tick], Climate L.S} (hc : Often C.Valid)
    {J : Type}
    {A B E : ∀ [Tick], Alphabet}
    {D : ∀ [Tick], Drum A} (hd : Drum.Good D)
    {D' : ∀ [Tick], Drum B} (hd' : Drum.Good D')
    {b c : ∀ [Tick], Band} {s : Side}

lemma Stroke.cost_level (y : ∀ [Tick], Stroke L D s b) (hd : Drum.Good D) :
    Moderate base (glim y.level) :=
  hd.size.of_le (by pulse; exact y.level_nonneg) (by pulse; exact y.level_le)

lemma Reel.cost_level (R : ∀ [Tick], Reel L D s J) (hd : Drum.Good D) :
    Moderate base (glim R.level) :=
  Stroke.cost_level (R.texture.stroke R.band R.texture.dummy) hd

variable [EN.PredictionResults]
include w hc hd hd'

private lemma flash [Fintype J] [Nonempty J]
    {R : ∀ [Tick], Reel L D s J} (hr : Reel.Runs C R)
    (y : ∀ [Tick], Stroke L D' s.flip b) (hb : Often b.Good) (n : ℕ)
    (p : ∀ [Tick], Port A E) (q : ∀ [Tick], Port B E)
    (u : ∀ [Tick], J)
    {x : HR} {t : ∀ [Tick], ℝ} (ht : Bar x t)
    (test : Route L s R.band c (fun k =>
      ∀ (i : ∀ [Tick], Row) (j : ∀ [Tick], (R.texture.pix (R.window i)).pane)
        (a : ∀ [Tick], y.pix.pane), Often (0 < (shot s k).area
          ((R.texture.pix (R.window i)).shape j) (y.pix.shape a)) →
        x ≤ dot (L.S.run p ((R.stroke i u).tag C j)) (L.S.run q (y.tag C a)))) :
    Fires R.band c
      (fun i => (L.slot s (R.window i)).run p (R.texture.flag C (R.window i) u))
      ((L.slot s.flip b).run q ((y.flag C).scale n)) (Nat.card J * (n * t)) := by
  obtain ⟨link,Z,rare,ok⟩ := test
  refine ⟨?_, Z, 0, rare, by rw [glim_zero]; exact moderate_zero, ?_⟩
  · rw [glim_mul,glim_std,glim_mul,glim_std]
    exact (limited_std _).moderate.mul ((limited_std _).moderate.mul ht.cost)
  intro i k hk ha
  have on : Often ((shot s k).On ((R.window i).shape L.D s) (b.shape L.D s.flip)) := by
    pulse [hk,link.good,(hr.journey.row i).good,hb] with hk g hi hb
    exact ⟨⟨g k hk,Nat.one_pos⟩,hi.short ..,hb.short ..⟩
  rw [show ink (hit (shot s k)
      ((L.slot s (R.window i)).run p (R.texture.flag C (R.window i) u))
      ((L.slot s.flip b).run q ((y.flag C).scale n))) = ink (hit (shot s k)
      ((R.texture.pix _).paint L.F (fun j =>
        (L.S.run p (R.texture.tag C (R.window i) u j)).scale (Nat.card J)))
      (y.pix.paint L.F (fun a => (L.S.run q (y.tag C a)).scale n))) by
    apply ink_congr
    pulse [w] with w
    simp only [Pixel.paint_scale _ w.sound.toSlotLaw,Pixel.paint_run _ w.sound.toSlotLaw,
      Texture.flag, Stroke.flag, Rack.run_scale]]
  have both (j : ∀ [Tick], (R.texture.pix (R.window i)).pane)
      (a : ∀ [Tick], y.pix.pane) :
      0 ≤ dot (L.S.run p ((R.stroke i u).tag C j)) (L.S.run q (y.tag C a)) ∧
      dot (L.S.run p ((R.stroke i u).tag C j)) (L.S.run q (y.tag C a)) ≤
        dot (L.S.run p (R.texture.tag C (R.window i) u j)) (L.S.run q (y.tag C a)) := by
    constructor
    · apply ink_nonneg
      pulse [hc, hd.amp, hd'.amp] with g d d'
      exact (bonus_step R.texture y u j a p q g d d').1
    · apply ink_le
      pulse [hc, hd.amp, hd'.amp] with g d d'
      exact (bonus_step R.texture y u j a p q g d d').2
  constructor
  · intro h
    apply le_ink_hit_paint w on ha
    intro j a pos
    rw [ink_nat_mul,ink_nat_mul,dot_nat_left,dot_nat_right]
    gcongr
    exact (ht.le _ (both j a).1 (ok k hk h i j a pos)).trans (both j a).2
  · intro _
    apply le_ink_hit_paint w on ha
    intro j a _
    rw [ink_zero,dot_nat_left,dot_nat_right]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
      ((both j a).1.trans (both j a).2))

variable [Fintype J] [Nonempty J]

lemma Reel.crossing
    {R : ∀ [Tick], Reel L D .low J} {S : ∀ [Tick], Reel L D' .high J}
    (hr : Runs C R) (hs : Runs C S)
    {p : ∀ [Tick], Port A E} {q : ∀ [Tick], Port B E}
    {ε : HR} (he : 0 ≤ ε) (hcros : Cross C R S p q ε) :
    (Nat.card J : HR)^2 * (ink S.level - 2*ε) ≤
      dot (L.F.board.run p R.z) (L.F.board.run q S.z) := by
  obtain ⟨t,lt,bt⟩ := bar (by pulse; exact D'.level_nonneg _) (cost_level S hd') he
  refine le_trans ?_ (hcros.1.crossing
    (σ := J) (τ := J) (x := R.texture.flag C) (y := S.texture.flag C)
    w hr.journey hs.journey hr.steam hs.steam hs.ready p q
    (Nat.card J * (Nat.card J * t)) ?_)
  · rw [ink_nat_mul,ink_nat_mul,←mul_assoc,sq]
    gcongr
  · intro u i v
    simp only [plain]
    apply flash w hc hd hd' hr (S.stroke i v) (hs.journey.row i).good _ _ _ u bt
    obtain ⟨l,Z,rare,ok⟩ := hcros
    exact ⟨l,Z,rare,fun k h hk i' => ok k h hk i' i u v⟩

omit hd'
namespace Reel

private lemma send {R : ∀ [Tick], Reel L D s J} (hr : Runs C R)
    {y : ∀ [Tick], Stroke L D s.flip b} (hy : Stroke.Lit C y)
    {value : ∀ [Tick], ℝ} {ε : HR} (he : 0 ≤ ε)
    (h0 : 0 ≤ glim value) (m : Moderate base (glim value))
    (test : Route L s R.band b (fun k =>
      ∀ (i : ∀ [Tick], Row) (u : ∀ [Tick], J)
        (j : ∀ [Tick], (R.texture.pix (R.window i)).pane)
        (a : ∀ [Tick], y.pix.pane), Often (0 < (shot s k).area
          ((R.texture.pix (R.window i)).shape j) (y.pix.shape a)) →
        ink value - ε ≤ dot (L.S.run (.refl A) ((R.stroke i u).tag C j))
          (L.S.run (.refl A) (y.tag C a)))) :
    Nat.card J * (ink value - 2*ε) ≤ dot ((L.atBand s.flip b).flag R.z) (y.flag C) := by
  obtain ⟨t,lt,bt⟩ := bar h0 m he
  have r := Steam.wave (σ := J) (x := R.texture.flag C) hr.steam
    w test.1 hr.journey hy.bench.good hy.bench
    (by pulse; exact ⟨rfl,le_rfl,le_rfl⟩) (.refl A) hy.cheap (Nat.card J * t) (by
      intro u
      have f := flash w hc hd hd hr y hy.bench.good 1 (.refl A) (.refl A) u bt (c := b) (by
        obtain ⟨l,Z,rare,ok⟩ := test
        exact ⟨l,Z,rare,fun k h hk i => ok k h hk i u⟩)
      simpa [← Score2.dilate_eq] using f)
  rw [ink_nat_mul] at r
  simpa using (mul_le_mul_of_nonneg_left lt (by positivity)).trans r

lemma send_up {R : ∀ [Tick], Reel L D .low J} (hr : Runs C R)
    {y : ∀ [Tick], Stroke L D .high b} (hy : Stroke.Lit C y)
    {ε : HR} (he : 0 ≤ ε) (hu : Up C R y ε) :
    Nat.card J * (ink y.level - 2*ε) ≤ dot ((L.atBand .high b).flag R.z) (y.flag C) :=
  send w hc hd hr hy he (by pulse; exact y.level_nonneg) (Stroke.cost_level y hd) hu

lemma send_down {R : ∀ [Tick], Reel L D .high J} (hr : Runs C R)
    {x : ∀ [Tick], Stroke L D .low b} (hx : Stroke.Lit C x)
    {ε : HR} (he : 0 ≤ ε) (hf : Down C R x ε) :
    Nat.card J * (ink R.level - 2*ε) ≤ dot ((L.atBand .low b).flag R.z) (x.flag C) := by
  apply send w hc hd hr hx he (by pulse; exact D.level_nonneg _) (cost_level R hd)
  obtain ⟨l,Z,rare,ok⟩ := hf
  refine ⟨l,Z,rare,?_⟩
  intro k h hk i u j a ha
  rw [dot_comm]
  exact ok k h hk i u a j ha

end Reel

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
