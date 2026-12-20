/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Carry
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Cut

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime} {x : ℝˢ}

variable {y w : ℝˢ} {j : ℕˢ}
variable {s t : Slot} {a b : Mode}
variable (hp : z.Has p) (hs : z.Live s)

lemma fits_sea (hp : z.Has p) (hx : z.Strip x) :
    Fits (z.stage₂ p x) (z.sea (p := p)) z.earth := by
  rw [← z.wall_sea]; exact z.master_fits₂ hp hx

/-- Evaluate double section. -/
def launch₂ (s : Slot) (p : HPrime) (x : ℝˢ) :
    (z.stage₂ p x).obj ⟶ₕ (z.hull₂ s p).obj :=
  render (z.Live s ∧ z.Strip x) _ _ _ _ _ _ 1
    (fun h hp => ⟨z.fits_sea hp h.2,z.model_hull₂ hp h.1⟩)

/-- Evaluate middle section. -/
def launch (s : Slot) (p : HPrime) (x : ℝˢ) :
    (z.stageY p x).obj ⟶ₕ (z.hull s p .canon).obj :=
  render (z.Live s ∧ z.Strip x) _ _ _ _ _ _ 1
    (fun h hp => ⟨z.master_fitsY hp h.2,z.model_hull hp h.1 z.valid_canon⟩)

@[legal] theorem legal_launch : Legal z.launch := by unfold launch; legal
@[legal] theorem legal_launch₂ : Legal z.launch₂ := by unfold launch₂; legal

section

lemma earth_plain (s) : z.earth ≤ z.plain (p := p) s := by rw [plain_eq]; exact le_sup_left

lemma stroke_two_four (K : z.soil p) : z.stroke 2 ◃ z.stroke 4 ◃ K = z.stroke 6 ◃ K := by
  rw [Wind.swap,stroke_four_two]
end
include hp hs

lemma plot_launch₂ (hx : z.Strip x) :
    Plot (z.stage₂ p x) (z.hull₂ s p) (z.launch₂ s p x)
      z.sea z.earth (z.baseboard (p := p) s) (z.plain s) 1 :=
  plot_render ⟨hs,hx⟩ hp (Rod.sends_one.mpr (z.sea_plain hp hs))
    (Rod.sends_one.mpr (z.earth_plain s))

lemma plot_launch (hx : z.Strip x) :
    Plot (z.stageY p x) (z.hull s p .canon) (z.launch s p x)
      z.tailstock z.stock (z.stern (p := p) s .canon) (z.bowtop s .canon) 1 := by
  have m := z.model_hull hp hs z.valid_canon
  refine plot_render ⟨hs,hx⟩ hp (Rod.sends_one.mpr ?_) (Rod.sends_one.mpr ?_)
  · exact sup_le m.low (by rw [stroke_two_four]; exact Wind.mono _ (z.earth_plain s))
  · exact sup_le m.high (Wind.mono _ (z.earth_plain s))

lemma clip_launch₂ (hx : z.Strip x) (l : t ≤ s) :
    (z.clipHull₂ s t p).comp (z.launch₂ s p x) = z.launch₂ t p x :=
  ((z.plot_clipHull₂ hp hs l).comp (z.plot_launch₂ hp hs hx)).eq
    (z.plot_launch₂ hp (hs.mono l) hx) (one_mul _)

lemma clip_launch (hx : z.Strip x) (l : t ≤ s) :
    (z.clipHull s t p .canon).comp (z.launch s p x) = z.launch t p x :=
  ((z.plot_clipHull hp hs z.valid_canon l).comp (z.plot_launch hp hs hx)).eq
    (z.plot_launch hp (hs.mono l) hx) (one_mul _)

omit hs
variable {M : z.mat} (g : z.Pass x y M)
include g

lemma plot_iy₂ :
    Plot (z.stage₂ p x) (z.stage₂ p y) (z.vy₂ p x y M)
      (z.sea (p := p)) z.earth z.sea z.earth (z.nib M) :=
  ⟨z.sign_iy₂ hp g, z.fits_sea hp g.left.strip,z.fits_sea hp g.right.strip,
    z.nib_sea g.ok,z.nib_earth g.ok⟩

lemma plot_iy :
    Plot (z.stageY p x) (z.stageY p y) (z.vy p x y M)
      (z.tailstock (p := p)) z.stock z.tailstock z.stock (z.nib M) :=
  ⟨z.sign_iy hp g,z.master_fitsY hp g.left.strip,z.master_fitsY hp g.right.strip,
    z.raise_send (z.nib_sea g.ok) ((Wind.sends ..).mpr (z.nib_earth g.ok)),
    z.raise_send (z.nib_sea g.ok) (z.nib_earth g.ok)⟩

include hs

lemma launch_iy₂ :
    (z.launch₂ s p y).comp (z.vy₂ p x y M) = (z.upright₂ s p M).comp (z.launch₂ s p x) :=
  ((z.plot_launch₂ hp hs g.right.strip).comp (z.plot_iy₂ hp g)).eq
    ((z.cruise_upright₂ hp hs g.ok).comp (z.plot_launch₂ hp hs g.left.strip)) (by simp)

lemma launch_iy :
    (z.launch s p y).comp (z.vy p x y M) =
      (z.upright s p .canon .canon M).comp (z.launch s p x) :=
  ((z.plot_launch hp hs g.right.strip).comp (z.plot_iy hp g)).eq
    ((z.cruise_upright hp hs z.valid_canon g.ok).comp (z.plot_launch hp hs g.left.strip))
    (by simp)

end Boat
end OAI.NumberTheory.RankCircuits.Square
