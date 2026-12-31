module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Lighting
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Contrast
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Tools
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Shop

/-!
# Deep synthesis for literal tiles

We can light the literal strokes in the deep regime, with spectator
room for both raw synthesis spools. Add static tags to the raw
readings as in Contrast; negligible error in the deep budget.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

open Analysis.Langlands ArithmeticGeometry.Langlands

open Logic.Langlands.Pulse Real

variable [Scope] [Clock] {M : Mission} {k : ℝ} {L : ∀ [Tick], Stage M}
  {B : ∀ [Tick], Pack.Box ℝ} {T P prec : ∀ [Tick], ℝ} {S : ∀ [Tick], Sheet M}
  {V A X : ∀ [Tick], Alphabet} {a : ∀ [Tick], Setup S V A}
  {s : Side} {b : ∀ [Tick], Band}

/-- Conditions in the deep horizon. -/
structure Stretch (k : ℝ) (L : ∀ [Tick], Stage M) (P : ∀ [Tick], ℝ)
    (B : ∀ [Tick], Pack.Box ℝ) (prec : ∀ [Tick], ℝ)
    (a : ∀ [Tick], Setup S V A) (T : ∀ [Tick], ℝ) (b : ∀ [Tick], Band) : Prop
    extends Paper k L P B prec S where
  tune : Tune prec a
  one : Often (1 ≤ T)
  small : Negligible base (glim (a.amp ^ 2 * (T + B.err)))
  hb : Window b
  fit : Often (Stage.FitsBand T b)

/-- Able to paint. -/
def Can (f : ∀ [Tick], L.pane s b → L.S.Flag A) : Prop :=
  Handy ((L.pix s b).paint L.F f)

namespace Stretch

variable (r : Stretch k L P B prec a T b)
  {f g : ∀ [Tick], L.pane s b → L.S.Flag A}

include r

lemma good : Drum.Good a.D := r.tune.good r.toPaper

lemma via (hg : Can g) (e : ∀ i : ∀ [Tick], L.pane s b, Hazy (f i) (g i)) : Can f :=
  hg.congr (Hazy.paint _ (works_slot r.world.works) e).symm

lemma static {x : ∀ [Tick], L.S.Flag A} (h : Mild x) :
    Can (s := s) (b := b) (fun _ => x) :=
  (h.handy_play r.world.works (r.world.bench r.hb s)).congr (hazy_of_eq (by
    pulse [works_slot r.world.works] with w
    exact (Pixel.paint_const _ w x).symm))

lemma add [Lamps] (hf : Can f) (hg : Can g) :
    Can (fun i => f i + g i) :=
  (Lamps.add r.world.works (r.world.bench r.hb s) hf hg).congr (hazy_of_eq (by
    pulse [works_slot r.world.works] with w
    exact (Pixel.paint_add _ w f g).symm))

lemma hot (p : ∀ [Tick], Port X (S.Body V)) :
    Can (s := s) (b := b) (fun _ => L.C.tag (p.trans a.mount) a.amp) :=
  r.static (mild_hot r.world r.good p)

lemma cold (p : ∀ [Tick], Port X (S.Body V)) :
    Can (s := s) (b := b) (fun _ => L.C.tag (p.trans a.mount) (-a.amp)) :=
  r.static (mild_cold r.world r.good p)

lemma raw [Lamps] {Y W : ∀ [Tick], Alphabet} {K : ℕ}
    (p : ∀ [Tick], Port Y (S.Body V)) (spare : ∀ [Tick], a.Room W)
    (q : ∀ [Tick], L.pane s b → Port X Y)
    (hq : Often (L.Synth s b K T (√cap) S.n 1 W q)) :
    Can (fun i => L.C.tag ((q i).trans (p.trans a.mount))
      (if s = .low then -a.amp else a.amp)) := by
  have logpos : Often (0 < log S.n) := by
    pulse [r.valid] with v; exact v.prec_pos.trans_le v.fine.1
  have m : Moderate base (glim (a.amp^2 * ((↑(1 : ℕ) : ℝ) * log S.n))) :=
    r.tune.size.of_le (by pulse [logpos] with e; positivity) (by
      pulse [r.valid] with v
      simpa only [Nat.cast_one, one_mul] using mul_le_mul_of_nonneg_left v.fine.2 (sq_nonneg a.amp))
  have sm : Negligible base (glim (a.amp^2 * (↑(1 : ℕ) : ℝ) * T)) :=
    r.small.mono (leO_of_abs_le (by
      pulse [r.valid, r.one] with v t
      rw [Nat.cast_one, mul_one, abs_mul, abs_mul, abs_of_pos (one_pos.trans_le t)]
      exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
        (by linarith [v.box.slack] : 0 ≤ B.err)).trans (le_abs_self _)) (abs_nonneg _)))
  have size : Moderate base (glim (a.amp^2 * log (Nat.card X))) :=
    mod_level r.good ((q (Classical.arbitrary _)).trans p)
  have h := handy_of_synth r.world r.hb r.tune.amp size logpos
    (by pulse; exact Nat.one_pos) (by pulse [r.one] with t; linarith) m sm hq

  unfold Setup.Room at spare
  choose j hj using @spare
  refine (Lamps.run ((hj).pre_left p).pair h).congr (hazy_of_eq ?_)
  pulse [works_slot r.world.works] with w
  simp only [Stage.tag, ← Pixel.paint_run _ w, ← Climate.tag_trans,
    Port.trans_assoc, Port.Apart.left_pair]

/-- Charge big enough to cover bank load and box error throughout. -/
def buffer (M : Mission) (T : ℝ) (B : Pack.Box ℝ) :=
  (M.constant M.d + M.d) * (T + B.err)

lemma coverage (s : Side) (i : ∀ [Tick], L.pane s b) :
    Often (1 ≤ buffer M T B ∧ B.err ≤ buffer M T B ∧
      ∀ j, |L.dir s b M.d i j| ≤ exp (buffer M T B)) := by
  pulse [r.fit, r.one, r.valid, r.world.valid] with fit t v w
  have c := M.one_le_constant M.d
  have err : 0 ≤ B.err := by linarith [v.box.slack]
  have e : M.load M.d b ≤ buffer M T B := by
    rw [Mission.load, buffer, add_mul]
    exact add_le_add
      (le_mul_of_one_le_right (by linarith) (by linarith))
      (mul_le_mul_of_nonneg_left (fit.time.trans (le_add_of_nonneg_right err)) (by positivity))
  refine ⟨(M.one_le_load ..).trans e, ?_, fun j =>
    (w.dir_le _ _ fit.toGood i j).trans (exp_le_exp.mpr e)⟩
  exact (le_add_of_nonneg_left (show 0 ≤ T by linarith)).trans
    (le_mul_of_one_le_left (by linarith)
      ((M.one_le_constant _).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))))

lemma haze (c d : ℝ) {x y : ∀ [Tick], L.S.Flag A}
    (h : Often (dist x y ^ 2 ≤ c * (a.amp^2 * (d * buffer M T B)))) : Hazy x y := by
  have e : ink (c * (a.amp^2 * (d * buffer M T B))) = 0 := by
    apply ink_eq_zero.mpr
    convert (limited_std (c*d*(M.constant M.d + M.d))).moderate.mul_negligible r.small using 1
    pulse
    rw [buffer]; ring
  refine hazy_gap2.mpr (le_antisymm ?_ (gap2_nonneg ..))
  rw [← e]; apply ink_le; pulse [h] with hd; exact hd

variable [Lamps] [Tile.ExposureAPI] [EN.PredictionResults]
  {W : ∀ [Tick], Alphabet} {K : ℕ} {D : ℝ}
  (tests : ∀ c f, Tile.RawTests M.r c f D)
  (spare : ∀ [Tick], a.Room W)
include tests spare

omit [Tile.ExposureAPI] in
lemma low (hq : Often (L.Synth .low b K T (√cap) S.n 1 W (fun i =>
      Stage.hide S.letter S.n (L.dir .low b M.d i) (Stage.fraction S.n)))) :
    Can ((a.low L M.d b true).tag L.C) := by
  have h := r.raw ((turn S.lowRaw).trans (.left ..)) spare _ hq
  refine r.via (r.add (r.add (r.hot (.left ..)) h)
    (r.hot (S.ridge.trans (.left ..)))) ?_
  intro i
  refine r.haze 4 D ?_
  pulse [r.coverage .low i, r.world.climate, r.tune.amp] with e c ha
  exact contrast_low (tests ..) c ((Port.left ..).trans a.mount) ha e.1 e.2.2

lemma high (hq : Often (L.Synth .high b K T (√cap) S.n 1 W (fun i =>
      Stage.bare S.n S.n (L.dir .high b M.d i) (fun _ : Fin 1 => 1)))) :
    Can ((a.high L M.d b true).tag L.C) := by
  have h := r.raw ((turn S.highRaw).trans (.left ..)) spare _ hq
  refine r.via (r.add h (r.add (r.hot ((S.low 0).trans (.left ..))) (r.cold (.left ..)))) ?_
  intro i
  refine r.haze 8 (D+k) ?_
  pulse [r.coverage .high i, r.valid, r.world.climate, r.tune.amp] with e v c ha
  exact contrast_high v (tests ..) c ((Port.left ..).trans a.mount) ha e.1 e.2.2 e.2.1

end Stretch

lemma Can.step (t : ∀ [Tick], Bool) (f : ∀ [Tick], Bool → L.pane s b → L.S.Flag A)
    (hf : ∀ x, Can (f x)) : Can (f t) := by
  by_cases e : Often (t = true)
  · exact (hf true).congr (hazy_of_eq (by pulse [e] with h; rw [h]))
  · exact (hf false).congr (hazy_of_eq (by
      pulse [often_not.mpr e] with h; rw [Bool.eq_false_iff.mpr h]))

omit [Scope] [Clock] in
lemma room {A V X Y : Alphabet} {S : Sheet M} {a : Setup S V A} (r : a.Room Y)
    (p : Port X Y) : a.Room X := let ⟨_, h⟩ := r; ⟨_, h.pre_right p⟩

public theorem deep [Lamps] [Tile.ExposureAPI] [EN.PredictionResults]
    {D : ℝ} (tests : ∀ c f, Tile.RawTests M.r c f D)
    (paper : Paper k L P B prec S) : Deep L B prec S := by
  intro T huge hz K kit lo hi
  have one : Often (1 ≤ T) := by pulse [huge.one_lt.le] with h; exact h
  have r := sqrt_cap_range hz
  have low : Often (∃ W, ∀ b, Stage.FitsBand T b →
      L.Synth .low b K T (√cap) S.n 1 W (fun i =>
        Stage.hide S.letter S.n (L.dir .low b M.d i) (Stage.fraction S.n))) := by
    pulse [kit, lo, hi, r] with k l h r
    obtain ⟨_, w⟩ := k.negative S.n l h
    exact ⟨_, fun b e => w b e _ r⟩
  have high : Often (∃ W, ∀ b, Stage.FitsBand T b →
      L.Synth .high b K T (√cap) S.n 1 W (fun i =>
        Stage.bare S.n S.n (L.dir .high b M.d i) (fun _ : Fin 1 => 1))) := by
    pulse [kit, lo, hi, r] with k l h r
    obtain ⟨_, w⟩ := k.positive S.n S.n 1 ⟨l, h, l, Nat.one_pos, by rwa [Nat.cast_one, one_mul]⟩
    exact ⟨_, fun b e => w _ (fun _ => mul_le_mul_of_nonneg_left
      (by rw [abs_one]; exact r.1.trans r.2) (by positivity)) b e _ r⟩

  have : Nonempty Alphabet := ⟨.ofFinite Unit⟩
  obtain ⟨W, w⟩ := low.choose
  obtain ⟨U, u⟩ := high.choose
  refine ⟨W.prod U, ?_⟩
  intro V A a tune small spare b hb fit
  have f : Stretch .. := ⟨paper, tune, one, small, hb, fit⟩
  constructor
  · intro live
    have can : Can ((a.low L M.d b live).tag L.C) := by
      refine Can.step live (fun x => (a.low L M.d b x).tag L.C) ?_
      rintro (_|_)
      · exact f.hot ((S.low 0).trans (.left ..))
      · exact f.low (K := K) tests (room spare (.left ..)) (by
          pulse [w, fit] with l g; exact l _ g)
    exact ⟨paper.world.bench hb _, can.cheap⟩
  · intro live
    have can : Can ((a.high L M.d b live).tag L.C) := by
      refine Can.step live (fun x => (a.high L M.d b x).tag L.C) ?_
      rintro (_|_)
      · exact f.hot ((S.high 0).trans (.left ..))
      · exact f.high (K := K) tests (room spare (.right ..)) (by
          pulse [u, fit] with l g; exact l _ g)
    exact ⟨paper.world.bench hb _, can.cheap⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
