module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Badge.Census
public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Driver
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.CornerAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Framing the badge

If tile shifts have negligible list-cost at zero and cartridge
rated, obtain calibrated reels on any good bands.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

open Analysis.Langlands

open GaloisReciprocity Tiles Logic.Langlands.Pulse Real

variable [Scope] [Clock] [PeriodRings] {p : ℕ} [Fact p.Prime]
variable {X : Input p} {r : ∀ [Tick], Badge X} {c : ∀ [Tick], Cartridge X r.m}
variable {K : ℝ} {d : ℕ}

/-- List costs negligible as fraction of badge weight. -/
def Dust (r : ∀ [Tick], Badge X) (x : ∀ [Tick], Block.D p r.m) : Prop :=
  ∃ e : ∀ [Tick], ℝ, Negligible base (glim (e/r.weight)) ∧
    Often ((r.tile.errors x).ncard ≤ exp e)

structure Rackup (K : ℝ) (d : ℕ) (r : ∀ [Tick], Badge X) (c : ∀ [Tick], Cartridge X r.m) :
    Prop extends Rated K d c where
  tall : Negligible base (glim r.weight⁻¹)
  zero : Dust r 0

lemma light : Moderate base (glim (r.drum.amp^2 * log (Nat.card r.word))) := by
  have : glim (r.drum.amp^2 * log (Nat.card r.word)) = glim (fun [Tick] => (4*X.q : ℝ)) := by
    pulse; exact r.full
  rw [this]
  exact (limited_std _).moderate

lemma drum_good : Drum.Good r.drum where
  amp := by pulse; exact r.amp.le
  size := by
    simp only [Badge.total]
    exact (limited_std _).moderate

namespace Rackup

variable {b : ∀ [Tick], Band}
variable (h : Rackup K d r c)
include h

lemma pair [EN.PredictionResults] (v : ∀ [Tick], X.V r.m) :
    Hazy (c.C.tag (r.x 0) r.drum.amp) (c.C.tag (r.duo v) r.drum.amp) := by
  obtain ⟨e,n,q⟩ := h.zero
  apply Hazy.symm
  apply hazy_gap2.mpr
  apply ink_eq_zero.mpr
  have : Negligible base (glim (4*(e/r.weight))) := by
    rw [glim_mul,glim_ofNat]
    exact (limited_ofNat _).moderate.mul_negligible n
  apply this.mono
  apply leO_of_abs_le
  pulse [q,h.climate] with q g
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (r.low_cost g v q).trans (le_abs_self _)

lemma duo [EN.PredictionResults] (hb : Bench c.L .high b)
    (v : ∀ [Tick], (c.pix .high b).pane → X.V r.m) :
    Handy ((c.pix .high b).paint c.L.F (fun i => c.C.tag (r.duo (v i)) r.drum.amp)) := by
  apply (h.fixed hb light (r.x 0)).congr
  refine Hazy.trans (y := ((c.pix .high b).paint c.L.F
    (fun _ => c.C.tag (r.x 0) r.drum.amp))) (hazy_of_eq ?_) ?_
  · pulse [h.slot] with a; exact (Pixel.paint_const _ a _).symm
  · apply Hazy.paint _ h.slot
    intro i
    exact h.pair _

variable [EN.PredictionResults]

lemma stroke {s : Side} (hb : Bench c.L s b) (j : ∀ [Tick], X.Axis) :
    Handy (((r.mast c s).stroke b j).flag c.C) := by
  have a : Often (0 ≤ r.drum.amp) := by pulse; exact r.amp.le
  have g : Often ((X.mode j : X.V r.m → _) = id ∨ X.mode j = fun _ : X.V r.m => 0) := by
    pulse; unfold Input.mode; by_cases e : j = 0 <;> simp [e]; exact .inl rfl
  cases s with
  | low =>
    have m := h.fixed hb light (r.upper.trans (.left _ (X.tail _)))
    have n := h.van hb a light _ g
    refine (m.add n h.works hb).congr (hazy_of_eq ?_)
    pulse [h.climate,h.slot] with v l
    rw [← Pixel.paint_const (c.pix _ _) l, ← Pixel.paint_add _ l,Stroke.flag]
    congr 1
    funext i
    erw [r.read_stroke]
    exact (r.split_x v _ r.amp.le).symm
  | high =>
    have m := h.duo hb (c.direction _ _ j)
    have n := h.cab hb a light _ g
    have cold := h.fixed hb (t := -r.drum.amp) (by simp only [neg_sq]; exact light)
      (.refl r.word)
    refine ((m.add n h.works hb).add cold h.works hb).congr (hazy_of_eq ?_)
    pulse [h.climate,h.slot] with v l
    rw [← Pixel.paint_const (c.pix _ _) l, ← Pixel.paint_add _ l,
      ← Pixel.paint_add _ l,Stroke.flag]
    congr 1
    funext i
    erw [r.read_stroke,Climate.tag_refl]
    exact r.clear v _ r.amp.le

lemma flag {s : Side} (hb : Bench c.L s b) (j : ∀ [Tick], X.Axis) :
    Handy ((r.mast c s).flag c.C b j) := by
  refine ((h.stroke hb j).scale h.works hb (c := fun [Tick] => (Nat.card X.Axis : ℝ))
    (by pulse; positivity) (limited_std _).moderate).congr (hazy_of_eq ?_)
  pulse [h.climate] with g
  exact (r.mast_flag g s b j).symm

end Rackup

def launch [Tick] (r : Badge X) (c : Cartridge X r.m) (bot : Bot c.L)
    (s : Side) (b : Band) : Reel c.L r.drum s X.Axis :=
  let a : Reel c.L r.drum s X.Axis := ⟨b,r.mast c s,0⟩
  ⟨b,r.mast c s,bot (a.recipe c.C)⟩

lemma Rackup.framed [EN.PredictionResults] (h : Rackup K d r c)
    {bot : ∀ [Tick], Bot c.L} (g : Engine bot)
    {s : Side} {b : ∀ [Tick], Band} (hb : Journey c.L s b) :
    Reel.Framed c.C (launch r c bot s b) 0 := by
  have ready : Recipe.Ready ((launch r c bot s b).recipe c.C) :=
    hb.ready (x := (r.mast c s).flag c.C)
      (fun i j => (h.flag (hb.row i) j).cheap)
  refine ⟨⟨hb, ready, g.answers ready⟩, ?_, r.palette s, ?_, ?_, ?_, ?_⟩
  · pulse
    exact r.size ..
  · pulse [hb.good,h.ok] with gb hc
    exact fun i => r.calibrated hc s (gb.cell i)
  · apply le_of_eq
    apply ink_eq_zero.mpr
    simp only [Badge.amp_sq,Badge.palette_cost,glim_mul]
    exact h.tall.mul_moderate (limited_std _).moderate
  · simp only [Badge.palette_rear,glim_zero]
    exact moderate_zero
  · simp only [Badge.palette_size, div_eq_mul_inv]
    exact ((limited_std _).moderate.pow 2).mul_negligible
      ((negligible_inv rich.pos.ne').mpr between.not_moderate)

end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
