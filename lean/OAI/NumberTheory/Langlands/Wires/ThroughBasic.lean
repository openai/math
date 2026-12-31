module

public import OAI.NumberTheory.Langlands.Wires.Size
import OAI.NumberTheory.Langlands.Length.H
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Basic wire estimates

Flatness and size of free windows. Under richness each object has bounded
width and bounded growth.

Reduction of window arrows.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac
open Depths

universe u

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C] (W : Wires N C)
variable {X Y Z : N} {d e : ℝ}

theorem len_eval_one (X : N) : len C (W.eval 1 X) = W.rank X := by
  rw [len_eval, max_eq_left zero_le_one, one_mul]

theorem rank_nonneg (X : N) : 0 ≤ W.rank X :=
  W.len_eval_one X ▸ (len C).nonneg (W.eval 1 X)

@[simp] theorem rank_zero : W.rank 0 = 0 := by
  rw [← len_eval_one]
  exact (len C).isZero ((W.eval 1).map_isZero (IsZeroA.zero _))

@[simp] theorem rank_bip (X Y : N) : W.rank (bip X Y) = W.rank X + W.rank Y := by
  rw [← len_eval_one, (len C).iso ((W.eval 1).bipIso _ _), Length.bip, len_eval_one,
    len_eval_one]

theorem rank_iso (i : IsoA X Y) : W.rank X = W.rank Y := by
  rw [← len_eval_one, ← len_eval_one]
  exact (len C).iso ((W.eval 1).iso i)

theorem killed_eval (d : ℝ) (X : N) : Killed d (W.eval d X) := by
  rw [Killed, ← W.down_ker (le_refl d), down_refl, Mor.ker_aid]

theorem h_eval (d : ℝ) (X : N) (t : ℝ) :
    (len C).h (W.eval d X) t = max (min t d) 0 * W.rank X := by
  rcases le_total d t with h|h
  · rw [min_eq_right h, (len C).h_killed ((W.killed_eval _ _).mono h), len_eval]
  · rw [min_eq_left h, ← len_eval, ← (len C).rk_epic (W.down_epic h X),
      (len C).rk_eq_quot_ker, down_ker]
    rfl

theorem h_eval_le (d : ℝ) (X : N) (t : ℝ) :
    (len C).h (W.eval d X) t ≤ max t 0 * W.rank X := by
  rw [h_eval]
  exact mul_le_mul_of_nonneg_right (max_le_max_right 0 (min_le_left ..)) (W.rank_nonneg X)

theorem flat_eval (d : ℝ) (X : N) : (len C).Flat d (W.eval d X) :=
  ⟨W.killed_eval _ _, _, W.h_eval d X⟩

section

variable [W.Rich]
include W

theorem depthBounded : (len C).DepthBounded where
  toBalanced := W.balanced
  bound A := by
    obtain ⟨d,X,f,h⟩ := W.cover A
    exact ⟨_, fun t => ((len C).h_epic h t).trans (W.h_eval_le _ _ _)⟩

theorem exists_killed (A : C) : ∃ d, Killed d A := by
  obtain ⟨d,X,f,h⟩ := W.cover A
  exact ⟨_, (W.killed_eval d X).epic h⟩

end

/-- Restrict domain width, factoring through shorter window. -/
def cutSrc (h : e ≤ d) {A : C} (f : Mor (W.eval d X) A) (hA : Killed e A) :
    Mor (W.eval e X) A :=
  (W.down_epic h X).desc f (by rw [down_ker]; exact hA.le_ker f)

@[simp] theorem down_cutSrc (h : e ≤ d) {A : C} (f : Mor (W.eval d X) A) (hA : Killed e A) :
    W.down h X ≫ₐ W.cutSrc h f hA = f :=
  (W.down_epic h X).seq_desc ..

/-- Reduce window arrow to a shorter width. -/
def res (h : e ≤ d) (f : Mor (W.eval d X) (W.eval d Y)) : Mor (W.eval e X) (W.eval e Y) :=
  W.cutSrc h (f ≫ₐ W.down h Y) (W.killed_eval ..)

theorem down_res (h : e ≤ d) (f : Mor (W.eval d X) (W.eval d Y)) :
    W.down h X ≫ₐ W.res h f = f ≫ₐ W.down h Y :=
  W.down_cutSrc ..

theorem res_eq_iff (h : e ≤ d) (f : Mor (W.eval d X) (W.eval d Y))
    (g : Mor (W.eval e X) (W.eval e Y)) :
    W.res h f = g ↔ f ≫ₐ W.down h Y = W.down h X ≫ₐ g := by
  rw [← (W.down_epic h X).cancel, down_res]

@[simp] theorem res_coeff (h : e ≤ d) (f : W.Mat X Y) :
    W.res h (W.coeff f d) = W.coeff f e :=
  (W.res_eq_iff ..).mpr (W.coeff_down ..)

@[simp] theorem res_map (h : e ≤ d) (f : Mor X Y) :
    W.res h ((W.eval d).map f) = (W.eval e).map f :=
  (W.res_eq_iff ..).mpr (W.down_nat ..)

@[simp] theorem res_refl (f : Mor (W.eval d X) (W.eval d Y)) :
    W.res (le_refl d) f = f := by
  rw [res_eq_iff, down_refl, down_refl, Mor.seq_aid, Mor.aid_seq]

theorem res_trans {a : ℝ} (k : a ≤ e) (h : e ≤ d)
    (f : Mor (W.eval d X) (W.eval d Y)) :
    W.res k (W.res h f) = W.res (k.trans h) f := by
  symm
  rw [res_eq_iff, ← W.down_seq h k, ← W.down_seq h k, Mor.seq_assoc,
    down_res, ← Mor.seq_assoc, ← down_res, Mor.seq_assoc]

@[simp] theorem res_aid (h : e ≤ d) (X : N) :
    W.res h (aid (W.eval d X)) = aid (W.eval e X) := by
  rw [res_eq_iff, Mor.seq_aid, Mor.aid_seq]

@[simp] theorem res_zero (h : e ≤ d) (X Y : N) :
    W.res h (0 : Mor (W.eval d X) (W.eval d Y)) = 0 := by
  rw [res_eq_iff, Mor.seq_zero, Mor.zero_seq]

@[simp] theorem res_seq (h : e ≤ d) (f : Mor (W.eval d X) (W.eval d Y))
    (g : Mor (W.eval d Y) (W.eval d Z)) :
    W.res h (f ≫ₐ g) = W.res h f ≫ₐ W.res h g := by
  rw [res_eq_iff, ← Mor.seq_assoc, down_res, Mor.seq_assoc, Mor.seq_assoc, down_res]

@[simp] theorem res_add (h : e ≤ d) (f g : Mor (W.eval d X) (W.eval d Y)) :
    W.res h (f + g) = W.res h f + W.res h g := by
  rw [res_eq_iff, Mor.seq_add, down_res, down_res, Mor.add_seq]

theorem rk_res_le (h : e ≤ d) (f : Mor (W.eval d X) (W.eval d Y)) :
    (len C).rk (W.res h f) ≤ (len C).rk f := by
  rw [← (len C).rk_epic_seq (W.down_epic h X), down_res]
  exact (len C).rk_seq_le_left ..

theorem crk_mono (f : W.Mat X Y) (h : e ≤ d) : W.crk e f ≤ W.crk d f := by
  rw [crk, ← W.res_coeff h]
  exact W.rk_res_le ..

end OAI.NumberTheory.Langlands.Wires
