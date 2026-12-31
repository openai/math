module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Window
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Handy
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.DeepKit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps

/-!
# Painting a single reading
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open Logic.Langlands.Pulse Real


section
variable {M : Mission} (L : Stage M) {s : Side} {b : Band}
  {A B X : Alphabet}

def Stage.tint (r : L.pane s b → Port X B) (t : ℝ) :=
  (L.pix s b).paint L.F (fun i => L.tag (r i) t)

lemma Stage.tint_trans (w : L.toMill.Works) (r : L.pane s b → Port X B) (p : Port B A) (t : ℝ) :
    L.tint (fun i => (r i).trans p) t = (L.slot s b).run p (L.tint r t) := by
  unfold tint tag
  rw [← Pixel.paint_run _ w.sound.toSlotLaw]
  simp only [Climate.tag_trans]
end

variable [Scope] [Clock] {M : Mission} {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
  {s : ∀ [Tick], Side} {b : ∀ [Tick], Band} {A B X spool : ∀ [Tick], Alphabet}
  {r : ∀ [Tick], L.pane s b → Port X B} {t : ∀ [Tick], ℝ}

lemma tinted_run (w : World L P)
    (h : Handy (L.tint (fun i => (r i).trans (.left _ spool)) t))
    (p : ∀ [Tick], Port B A) (room : ∀ [Tick], ∃ q : Port spool A, p.Apart q) :
    Handy ((L.slot s b).run p (L.tint r t)) := by
  choose q g using @room
  apply (h.run g.pair).congr
  apply hazy_of_eq
  pulse [w.works] with w
  rw [Stage.tint_trans _ w, ← Rack.run_trans,g.left_pair]

lemma tinted (w : World L P)
    (h : Handy (L.tint (fun i => (r i).trans (.left _ spool)) t))
    (p : ∀ [Tick], Port B A) (room : ∀ [Tick], ∃ q : Port spool A, p.Apart q) :
    Handy (L.tint (fun i => (r i).trans p) t) :=
  (tinted_run w h p room).congr (hazy_of_eq (by
    pulse [w.works] with w
    exact (L.tint_trans w _ _ _).symm))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
