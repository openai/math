/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Arc
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Wake
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Grid

@[expose] public section
noncomputable section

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

variable {s : Slot} {d : z.Pulse p} {t : z.G.R}

/-- Digit test via slot. -/
abbrev levelSlot (s : Slot) (p x) (j : ℕˢ) (t : z.G.R) : (z.stageY p x).Sub :=
  (z.launch s p x).preimage ((z.rowPower s p .canon j).range ⊔
    (z.hull s p .canon).obj.rollIm t)

/-- Corresponding test via arc. -/
abbrev levelArc (s : Slot) (p x) (y : ℝˢ) (t : z.G.R) : (z.stageY p x).Sub :=
  ((z.lunar p y s.a s.b).comp (z.snip p x y)).preimage ((z.stageY p y).obj.rollIm t)

lemma marks_levelArc (s : Slot) (hx : z.Strip x) (hy : z.Digits p j y)
    (u : z.Plays d t) :
    Marks (z.stageY p x) (z.levelArc s p x y t)
      ((z.bow s.a s.b).pull (z.raise (z.grid j d z.earth))) := by
  have f := (z.sign_lunar hy s.a s.b).bow_comp (z.sign_snip hx hy)
  rw [mul_one] at f
  rw [←rim_grid]
  exact f.preimage ((z.model_stageY hy).wind u) le_sup_left

variable (hs : z.Live s) (hx : z.Strip x)
include hs hx

lemma marks_levelSlot (hp : z.Has p) (j) (u : z.Plays d t) :
    Marks (z.stageY p x) (z.levelSlot s p x j t)
      (z.stroke 2 ◃ z.grid j d (z.plain s)) := by
  have r := z.marks_hull_roll hp hs z.valid_canon u
  have l := z.marks_power hp hs z.valid_canon j
  rw [wake_eq] at r l
  have m := z.model_hull hp hs z.valid_canon
  have k := (z.plot_launch hp hs hx).paints.preimage
    (m.sup l le_sup_left (sup_le m.le (z.ballast_le_nat ..)) r le_sup_left
      (sup_le m.le (z.gust_le ..))) (le_sup_left.trans le_sup_left)
  rw [Rod.one_pull,←wake_eq,←wake_eq,wake,wake,←Wind.sup] at k
  rwa [←sup_assoc, sup_eq_left.mpr le_sup_left,sup_assoc] at k

lemma level_le (hy : z.Digits p j y) (u : z.Plays d t) :
    z.levelArc s p x y t ≤ z.levelSlot s p x j t :=
  (z.marks_levelArc s hx hy u).le (z.marks_levelSlot hs hx hy.hp j u)
    (z.pull_grid (z.sea_plain hy.hp hs) j d)

variable {h : ℝˢ}

lemma level_eq (hy : z.Digits p j y) (mh : z.G.Mod h)
    (l : y + h*s.b ≤ₐ[z.G.v] s.t*p.log) :
    z.levelSlot s p x j (z.G.res h) = z.levelArc s p x y (z.G.res h) := by
  rcases le_or_gt (z.G.res h) 0 with n|pos
  · simp [levelSlot,levelArc,rollIm_nonpos' _ n]
  obtain ⟨d,u,k⟩ := z.pulse_low (p := p) hs mh pos (x := z.ask p s - z.fare p j)
    (by trop [hy.approx,z.ask_approx hy.hp s])
  refine le_antisymm ?_ (z.level_le hs hx hy u)
  rw [← inf_top_eq (z.levelSlot ..)]
  exact ((z.marks_levelSlot hs hx hy.hp j u).inf (z.master_fitsY hy.hp hx).marks_top).le
    (z.marks_levelArc s hx hy u) (z.stock_grid (z.sea_plain hy.hp hs) j d (fun c g => le_sub_iff_add_le'.mp (k c g)))

lemma level_slot (hp : z.Has p) (hy : z.Strip y) (mh : z.G.Mod h)
    (l : s.t*p.log + h*s.b ≤ₐ[z.G.v] y) :
    z.levelArc s p x y (z.G.res h) ≤
      (z.launch s p x).preimage ((z.hull s p .canon).obj.rollIm (z.G.res h)) := by
  rcases le_or_gt (z.G.res h) 0 with n|pos
  · simp [rollIm_nonpos' _ n]
  have u := z.plays_of_beats (z.beats_pulse (show 0 ≤ h by rtrop) p) mh
  have hy := z.step_digits hp hy
  have k := z.level_le hs hx hy u
  have g := z.power_range_le hp hs z.valid_canon (e := z.step p y) mh
    (by rw [flag_canon,mul_one]; trop [hy.approx])
  rwa [levelSlot,sup_of_le_right g] at k

end Boat
end OAI.NumberTheory.RankCircuits.Square
