module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pick
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Through
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Gauge
public import OAI.NumberTheory.Langlands.ScoreClip
public import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Frame sessions

Within a session (frame hypotheses with chosen palette), test
the pressure against static readings. This gives axis alignment
and a positivity property.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse

/-- Ingredients to be supplied separately for the frame estimate. -/
class SessionKit : Prop where
  clip [Scope] [Clock] {S : ∀ [Tick], Static} {C : ∀ [Tick], Climate S}
      (h : Often C.Valid) {A : ∀ [Tick], Alphabet}
      {x : ∀ [Tick], S.Flag A} (hp : Often (Placed C x)) (ht : Tame x) :
    Hazy x (x.clip (-nib) nib)
  reduce [Scope] [Clock] {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet}
      (h : Often L.Works) {X : ∀ [Tick], Shape L.K}
      (hx : Often ((L.F.slot X).rank = 1)) :
    Preserve (fun x : L.F.board.Flag A => (L.F.reduce X).flag x)

variable [Scope] [Clock] {J : Type} [Fintype J] [Nonempty J]
    {L : ∀ [Tick], Mill} {A : ∀ [Tick], Alphabet} {D : ∀ [Tick], Drum A}
    {s : Side}

structure Session (C : ∀ [Tick], Climate L.S)
    (T : ∀ [Tick], Texture L D s J)
    (r : ∀ [Tick], Roster)
    (z : ∀ [Tick], L.F.board.Flag A)
    (P : ∀ [Tick], Palette D s J) (ε : HR) : Prop where
  gauge : Gauge D C
  works : Often L.Works
  ready : Recipe.Ready (T.recipe C r)
  steam : Steam (T.recipe C r) z
  size : Often T.Size
  cal : Often (∀ i, P.Calibrates T (r.band i))
  cost : ink (D.amp ^ 2 * P.error) ≤ ε
  rear : Moderate base (glim (D.level P.panel.rear))
  small : Negligible base (glim (fun [Tick] => (Nat.card P.colors : ℝ)) ^ 2 / rate)

namespace Session

variable
    {C : ∀ [Tick], Climate L.S}
    {T : ∀ [Tick], Texture L D s J}
    {r : ∀ [Tick], Roster}
    {z : ∀ [Tick], L.F.board.Flag A}
    {P : ∀ [Tick], Palette D s J} {ε : HR}
    (h : Session C T r z P ε)

include h

lemma rank : Often (L.F.board.rank = 1) := by
  pulse [h.works] with w; exact w.sound.board_rank

lemma band : Often (∀ i, (r.band i).Good) :=
  often_forall.mpr fun i => (h.ready.bench i).good

variable [SessionKit] {B : ∀ [Tick], Alphabet}

lemma test (p : ∀ [Tick], Port A B) {x : ∀ [Tick], L.S.Flag B}
    (xp : Often (Placed C x)) (xt : Tame x) :
    ink ((T.recipe C r).board p (L.F.board.play x)) ≤
      dot (L.F.board.run p z) (L.F.board.play x) := by
  refine h.steam.test p _ (xt.play h.rank) ?_
  refine ⟨L.F.board.play (x.clip (-nib) nib),
    (SessionKit.clip h.gauge.climate xp xt).play h.rank, ?_, 0, ink_zero, ?_⟩
  · unfold Fits
    pulse
    apply Screen.play_inRange
    have le : nib ≤ cap :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one.trans cap_ge,
        le_trans (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans cap_ge, by nlinarith [cap_ge]⟩)
          (by nlinarith [cap_ge])⟩
    exact (Score.inRange_clip _ (by linarith [nib_pos])).mono (neg_le_neg le) le
  · pulse [h.works] with w
    simp [Fee.toll,w.sound.cost_total]

lemma tune : InTune D C z (copies (Nat.card J) s * ink D.f - ink D.l) := by
  refine h.gauge.tune h.rank h.steam.tame ?_ ?_
  · have t := h.test (.refl A)
      (by pulse [h.gauge.climate] with hc; exact placed_tag hc ..) h.gauge.opp.one
    simp only [Rack.run_refl] at t
    refine le_trans (le_of_eq ?_) t
    rw [← ink_nat_mul,← ink_sub]
    apply ink_congr
    pulse [h.size,h.works,h.gauge.climate,h.band] with ht w hc b
    exact (ht.board_full w hc b).symm
  · have t := h.test (.refl A)
      (by pulse [h.gauge.climate] with hc; exact placed_tag hc ..) h.gauge.opp.two
    simp only [Rack.run_refl] at t
    refine le_trans (le_of_eq ?_) t
    rw [← ink_nat_mul,← ink_sub,← ink_neg]
    apply ink_congr
    pulse [h.size,h.works,h.gauge.climate,h.band] with ht w hc b
    exact (ht.board_cold w hc b).symm

lemma positive (p : ∀ [Tick], Port A B) {x : ∀ [Tick], L.S.Flag B}
    (xp : Often (Placed C x)) (xt : Tame x)
    (pos : Often (∀ (Y : Alphabet) (q : Port Y D.body),
      0 ≤ pairing (L.S.run p (D.tag C q)) x)) :
    0 ≤ dot (L.F.board.run p z) (L.F.board.play x) := by
  refine (ink_nonneg ?_).trans (h.test p xp xt)
  pulse [pos,h.works,h.gauge.climate] with pos w hc
  unfold Recipe.board
  refine Finset.expect_nonneg fun i _ => ?_
  rw [Beam.flag_play]
  let b := r.band i.1
  change 0 ≤ pairing ((L.slot s b).run p (T.flag C b i.2)) ((L.slot s b).play x)
  have law := w.sound.toSlotLaw
  erw [Texture.flag,Rack.run_scale,← Score2.dilate_eq,pairing_dilate _ _ (Nat.cast_nonneg _)]
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  rw [← Pixel.paint_run _ law,← Pixel.paint_const (T.pix b) law x,
    Score2.pairing_eq,Pixel.pair_paint _ law]
  refine Finset.sum_nonneg fun j _ => mul_nonneg ((T.pix b).wt_nonneg j) ?_
  obtain ⟨_,q,_,eq⟩ := T.page b i.2 j
  rw [eq C hc,←Score2.pairing_eq]
  exact pos _ q

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
