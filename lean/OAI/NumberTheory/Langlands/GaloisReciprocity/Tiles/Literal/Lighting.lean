module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Access
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Recipe.Shift
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Multiples
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Power
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hearth

/-!
# Lighting recipes on a window

Obtain running reels from row-wise cheap strokes. Also translates
of the same recipe by cold static.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

open Logic.Langlands.Pulse

/-- A few closure properties of Handy flags. -/
class Lamps : Prop where
  add [Scope] [Clock] {A : ∀ [Tick], Alphabet} {L : ∀ [Tick], Mill}
    {s : ∀ [Tick], Side} {b : ∀ [Tick], Band}
    (hw : Often L.Works) (hb : Bench L s b) {x y : ∀ [Tick], (L.slot s b).Flag A} :
    Handy x → Handy y → Handy (x+y)
  mul [Scope] [Clock] {A : ∀ [Tick], Alphabet} {L : ∀ [Tick], Mill}
    {s : ∀ [Tick], Side} {b : ∀ [Tick], Band}
    (hw : Often L.Works) (hb : Bench L s b) {x : ∀ [Tick], (L.slot s b).Flag A}
    (n : ℕ) : Handy x → Handy (x.scale n)
  run [Scope] [Clock] {A B : ∀ [Tick], Alphabet} {L : ∀ [Tick], Mill}
    {s : ∀ [Tick], Side} {b : ∀ [Tick], Band} {x : ∀ [Tick], (L.slot s b).Flag A}
    (q : ∀ [Tick], Port A B) :
    Handy x → Handy ((L.slot s b).run q x)

variable [Scope] [Clock] [Lamps] {M : Mission} {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
  {A V : ∀ [Tick], Alphabet} {b : ∀ [Tick], Band}

section Connect

variable {D : ∀ [Tick], Drum A} {J : Type} {s : Side}
  (w : World L P) (g : Drum.Good D)
include w g

lemma handy_flag (T : ∀ [Tick], Texture L.toMill D s J) (hb : Window b) (j : ∀ [Tick], J)
    (h : Cheap ((T.stroke b j).flag L.C)) :
    Handy (T.flag L.C b j) := by
  have v := w.bench hb s
  have x : Handy ((T.stroke b j).flag L.C) := ⟨mild_stroke w g _, h⟩
  unfold Texture.flag
  apply Lamps.mul w.works v
  by_cases o : Often (T.Plus j)
  · have m : Mild (D.extra L.C) := mild_hot w g _
    refine (Lamps.add w.works v x (m.handy_play w.works v)).congr (hazy_of_eq ?_)
    pulse [o, works_slot w.works] with e r
    unfold Texture.tag
    simp only [ite_eq_left e, Texture.stroke, Stroke.flag,
      Pixel.paint_add _ r, Pixel.paint_const _ r]
  · refine x.congr (hazy_of_eq ?_)
    pulse [often_not.mpr o] with e
    unfold Texture.tag
    simp only [ite_eq_right e, add_zero]
    rfl

variable [Fintype J] [Nonempty J] {bot : ∀ [Tick], Bot L.toMill}

/-- Running reel with Handy inputs. -/
structure Glows (R : ∀ [Tick], Reel L.toMill D s J) : Prop extends Reel.Runs L.C R where
  handy (i : ∀ [Tick], (R.recipe L.C).cell) : Handy ((R.recipe L.C).x i)

lemma glows (T : ∀ [Tick], Texture L.toMill D s J) (hb : Window b) (e : Engine bot)
    (h : ∀ (i : ∀ [Tick], Row) (j : ∀ [Tick], J), Cheap ((T.stroke (b.cell i) j).flag L.C)) :
    Glows (⟨b, T, bot (b.layout L.toMill s J (T.flag L.C))⟩) := by
  have jour := w.travel hb s
  have ready := jour.ready (σ := J) (x := T.flag L.C)
    fun i j => (handy_flag w g T (hb.row i) j (h i j)).cheap
  exact ⟨⟨jour, ready, e.answers ready⟩,
    fun i => handy_flag w g T (hb.row i.1) _ (h i.1 i.2)⟩

variable {R : ∀ [Tick], Reel L.toMill D s J}

omit g in
lemma Glows.ready_shift (h : Glows R) {u : ∀ [Tick], L.S.Flag A} (m : Mild u) :
    Recipe.Ready ((R.recipe L.C).shift u) :=
  ⟨by pulse [h.ready.good] with b; exact ⟨b.1, b.2⟩, h.ready.many, h.ready.size, h.ready.bench, fun i =>
    (Lamps.add w.works (h.ready.bench i.1) (h.handy i) (m.handy_play w.works (h.ready.bench i.1))).cheap⟩

omit [Lamps] in
lemma Glows.grace (h : Glows R) (n : ℕ) :
    Recipe.Grace (R.recipe L.C) ((D.cold L.C).scale n) ((D.full L.C).scale n) := by
  have m := (limited_std (n:ℝ)).moderate (s := base)
  have nn : 0 ≤ glim (fun [Tick] => (n : ℝ)) := by pulse; positivity
  have o : Opp (D.cold L.C) (D.full L.C) := (opp_tag w.climate _ g.size).symm
  refine ⟨w.works, h.ready, (mild_freeze w g).scale nn m, (mild_full w g).scale nn m,
    o.multiple n, fun i => ?_⟩
  have b := h.ready.bench i.1
  simp only [Screen.play_scale]
  refine Along.axis_multiple ⟨o.play (b.rank w.works), (h.handy i).tame, ?_⟩ n
  unfold dot
  rw [← ink_add, ← ink_zero]
  apply ink_congr
  pulse [w.works, w.climate, b.good] with v c a
  have z := R.texture.flag_meter v c a i.2
  exact (congrArg₂ (· + ·) z.cold z.full).trans (neg_add_cancel _)

/-- The centered response may be treated as the answer to the
translated recipe. -/
lemma Glows.center (p : Recipe.BoardPays L.toMill) (h : Glows R) (e : Engine bot) :
    ∃ y : ∀ [Tick], L.F.board.Flag A,
      Steam ((R.recipe L.C).shift ((D.cold L.C).scale (copies (Nat.card J) s))) y ∧
        Hazy (R.center L.C) y := by
  have gh := h.grace w g (copies (Nat.card J) s)
  have r := h.ready_shift w gh.mild
  have a := e.answers r
  exact ⟨_, a, by simpa only [Reel.center, Drum.center, Screen.play_scale] using
    Recipe.shift_response p gh r h.steam a⟩

end Connect

variable {S : ∀ [Tick], Sheet M} {a : ∀ [Tick], Setup S V A}
  {d : ℕ} {bot : ∀ [Tick], Bot L.toMill}

lemma glows_pair (w : World L P) (g : Drum.Good a.D) (hb : Window b) (e : Engine bot)
    (h : ∀ i : ∀ [Tick], Row, OpenBand a L d (b.cell i)) :
    Glows (a.lowReel L d bot b) ∧ Glows (a.highReel L d bot b) := by
  constructor
  · apply glows w g (a.lowTex L d) hb e
    intro i j
    exact ((h i).low j.isSome).cheap
  · apply glows w g (a.highTex L d) hb e
    intro i j
    exact ((h i).high j.isSome).cheap

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
