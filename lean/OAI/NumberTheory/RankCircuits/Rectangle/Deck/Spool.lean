/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Sheet
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Bars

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

variable {j : ℕˢ}
local notation "rect" => z.wall (p := p)
local notation "raise" => z.raise (p := p)
local notation "k" => z.countMaster p

lemma marks_film (h : z.Digits p j x) :
    Marks (z.stage₂ p x) (z.film x p) (rect j 2) := by
  rw [← z.wall_2 j]; exact (z.model_stage₂ h).wind (z.plays_film p)

lemma model_film (h : z.Digits p j x) :
    Model (z.stageFilm p x) (rect j 8) (rect j 2) :=
  (z.model_stage₂ h).sub (z.marks_film h) (z.wall_anti le_rfl (by norm_num)) (z.wall_earth ..)

lemma marks_film_exit (h : z.Digits p j x) :
    Marks (z.stageFilm p x) ((z.stageFilm p x).obj.rollIm z.B) (rect j 6) := by
  rw [← z.wall_6 j]; exact (z.model_film h).wind (z.plays_bar p)

lemma model_stageY_wide (h : z.Digits p j x) :
    Model (z.stageY p x) (rect j 6) (rect j 2) :=
  (z.model_film h).quo (z.marks_film_exit h) (z.wall_anti le_rfl (by norm_num))
    (z.wall_anti le_rfl (by norm_num))

lemma master_marks_film (hp : z.Has p) (hx : z.Strip x) :
    Marks (z.stage₂ p x) (z.film x p) (rect k 2) := by
  have h := z.step_digits hp hx
  exact (z.master_fits₂ hp hx).roll_mark (z.plays_film p)
    (z.wall_anti le_rfl (by norm_num))
    (by rw [← Rod.send_iff, ← z.gust_pen, ← z.wall_2 k]; exact le_sup_right)
    (z.marks_film h) (z.wall_anti h.bound le_rfl)

lemma master_fits_film (hp : z.Has p) (hx : z.Strip x) :
    Fits (z.stageFilm p x) (rect k 8) (rect k 2) :=
  (z.master_fits₂ hp hx).sub (z.master_marks_film hp hx)
    (z.wall_anti le_rfl (by norm_num)) (z.wall_earth ..)

lemma master_marks_exit (hp : z.Has p) (hx : z.Strip x) :
    Marks (z.stageFilm p x) ((z.stageFilm p x).obj.rollIm z.B) (rect k 6) := by
  have h := z.step_digits hp hx
  exact (z.master_fits_film hp hx).roll_mark (z.plays_bar p)
    (z.wall_anti le_rfl (by norm_num))
    (by rw [← Rod.send_iff, ← z.gust_pen, ← z.wall_6 k]; exact le_sup_right)
    (z.marks_film_exit h) (z.wall_anti h.bound le_rfl)

lemma master_fitsY (hp : z.Has p) (hx : z.Strip x) :
    Fits (z.stageY p x) (raise (z.stroke 4 ◃ z.earth)) (raise z.earth) := by
  have w : raise (z.stroke 4 ◃ z.earth) = rect k 6 := by
    rw [Params.raise, ← Wind.mul, ← z.stroke_add,show (2:ℕˢ)+4=6 by norm_num,
      ← z.wall_sea,wall,sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)]
    rfl
  rw [w,z.raise_earth]
  exact (z.master_fits_film hp hx).quo (z.master_marks_exit hp hx)
    (z.wall_anti le_rfl (by norm_num)) (z.wall_anti le_rfl (by norm_num))

lemma model_stageY (h : z.Digits p j x) :
    Model (z.stageY p x) (raise (rect j 4)) (raise z.earth) := by
  rw [← z.cross_6 h.bound]
  refine (z.model_stageY_wide h).tighten le_sup_left ?_
    (by rw [z.raise_earth]; exact (z.wall_earth ..).trans le_sup_right)
    (z.master_fitsY h.hp h.strip).num
  rw [Params.raise, ← sup_assoc,sup_of_le_left (z.sea_wall h.bound (by norm_num)),
    wall, sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)]
  rfl

end Boat
end OAI.NumberTheory.RankCircuits.Square
