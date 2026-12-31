module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Pilot
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive.Plank
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Temperature

/-!
# Real pilot

Use the Core in which the low slot cools a `Word` while
preserving Y after a column shift, and phases are measured
on Y directly. This realizes the needed shift differences
in the `Pilot` specification (using the phase prediction),
leaving the budget questions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
open ArithmeticGeometry.Langlands.Pack Logic.Langlands.Pulse Real

variable {M : Mission}

section
variable (L : Stage M) {a : Pad ℝ} [NeZero a.radix] {n : ℕ} [NeZero n]
  {Core : Alphabet} (p : Port (Base a M.r n) Core)

/-- Phase dither pilot for the dive. -/
def vessel : Sweep.Pilot L.toMill a where
  C := L.C
  Core := Core
  lo := L.pix .low
  hi := L.pix .high
  v b i := hide p (L.dir .low b M.d i)
  f b t j := phase p (L.dir .high b M.d j) t

lemma seat (w : L.toMill.Works) (c : L.C.Valid) (b : Band) :
    (vessel L p).deck.x b 0 =
      L.veil .low b (temp a) (p.trans (.left ..)) a.shift := by
  unfold Stage.veil
  rw [← Pixel.paint_run _ w.sound.toSlotLaw]
  apply congrArg ((L.pix .low b).paint L.F)
  funext i
  change L.pane .low b at i
  change Veil.low L.C (hide p (L.dir .low b M.d i)) 0 = _
  rw [Veil.low_init c]
  unfold Stage.tag
  rw [← Climate.tag_trans]
  rfl

end

variable [Scope] [Clock]
    {T : ∀ [Tick], ℝ} {a : ∀ [Tick], Pad ℝ} [∀ [Tick], NeZero a.radix]
    {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ} {n : ∀ [Tick], ℕ} [∀ [Tick], NeZero n]
    {Core : ∀ [Tick], Alphabet} (p : ∀ [Tick], Port (Base a M.r n) Core)

lemma Lodge.steers (l : Lodge T a L P n)
    (hide : ∀ {b : ∀ [Tick], Band}, Docked (2*T) b → Handy ((vessel L p).hide b))
    (ask : ∀ {c : ∀ [Tick], Band}, Docked (2*T) c →
      ∀ {θ : ∀ [Tick], Fin a.digits → ℝ}, Often (a.permits θ) → Cheap ((vessel L p).deck.y c θ)) :
    Sweep.Steers T realBase (M.value M.d) (vessel L p) where
  toGround := l.ground
  test := l.test
  limit := l.limit
  climate := l.world.climate
  get _ := by pulse; intros; rfl
  hide := hide
  ask := ask
  forwards {b c} hb hc {_} hz {_} hp := by
    pulse [l.safe,l.heading hb .low,l.heading hc .high,l.rays hb hc hz,hp] with s u v w g
    intro i j e
    obtain ⟨_,m,y⟩ := s.predicts p (u i) (v j) (w i j e) g
    exact ⟨_,m,fun _ a _ b o k => (y _ _ a b o k).trans
      (exp_le_exp.mpr (by linarith [Veil.g_pos s.toValid]))⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Dive
