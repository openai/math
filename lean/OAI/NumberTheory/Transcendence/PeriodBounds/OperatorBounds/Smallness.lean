module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ResourceBounds
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Radius

/-!
# Connecting smallness notions

Basic resource counting. The card budget (positive integer)
accumulates multiplicatively. With cloud radius ≤ r,
the old syntax then accepts error four times r times log of the budget.

Adapted from Schanuel.Presentation Cell and TensorBound.{Small,Rad}.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation
open Filter

namespace Carded
variable {X : Type} {g : Gen X} {n : ℕ} {a : ℝ}

lemma pos (h : Carded g n a) : 0 < n := by
  induction h with
  | mono _ h _ ih => exact ih.trans_le h
  | wire | pulse | void => exact Nat.one_pos
  | push | rows => assumption
  | prod _ _ ih j => exact Nat.mul_pos ih j
  | sigma _ ih => exact Nat.mul_pos Fintype.card_pos (ih Classical.ofNonempty)

lemma small_of_rad (h : Carded g n a) {r : ℝ} (hr : g.portLayout.rad ≤ r) :
    g.Small (4 * r * Real.log n) a := by
  induction h with
  | mono s h k ih =>
    exact (ih hr).mono (mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.mpr s.pos) (Nat.cast_le.mpr h))
        (mul_nonneg (by norm_num) ((PortLayout.rad_nonneg _).trans hr))) k
  | wire => simp; exact .wire ..
  | pulse => simp; exact .pulse ..
  | void => simp; exact .void ..
  | push _ _ _ ih => exact .push (ih hr) _ _
  | rows _ _ _ ih => exact .rows (ih hr) _ _
  | @prod _ _ g k _ _ _ _ s t ih j =>
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr s.pos.ne')
      (Nat.cast_ne_zero.mpr t.pos.ne'), mul_add]
    exact .prod (ih ((PortLayout.rad_prod_l _ k.portLayout).trans hr))
      (j ((PortLayout.rad_prod_r g.portLayout _).trans hr))
  | @sigma I _ _ _ g _ _ s ih =>
    rw [Nat.cast_mul, Real.log_mul (by positivity)
      (Nat.cast_ne_zero.mpr (s Classical.ofNonempty).pos.ne'), mul_add, add_comm]
    have h (i : I) : (g i).portLayout.rad ≤ r :=
      (PortLayout.rad_piece (fun j => (g j).portLayout) i).trans hr
    exact .sigma (fun i => ih i (h i)) _ h

lemma small (h : Carded g n a) :
    g.Small (4 * g.portLayout.rad * Real.log n) a := h.small_of_rad le_rfl

lemma nonneg (h : Carded g n a) : 0 ≤ a := h.small.size_nonneg

end Carded

variable {ι : Type} {m : ValuedScale ι} {d : Bulk ι}

lemma Carded.mild {X : ι → Type} {g : ∀ i, Gen (X i)} {n : ι → ℕ} {a : ι → ℝ}
    (h : ∀ i, Carded (g i) (n i) (a i))
    (hrad : Cap m.U (fun i => (g i).portLayout.rad / m.eps i))
    (hn : m.Polyn n) :
    ∃ e : ι → ℝ, m.Mild (fun i => e i / m.eps i) ∧ ∀ i, (g i).Small (e i) (a i) := by
  refine ⟨_, ?_, fun i => (h i).small⟩
  refine ((hrad.mild.const_mul (show (0:ℝ) ≤ 4 by norm_num)).mul
    (hn.mild_log (.of_forall fun i => (h i).pos)) ?_).of_le ?_
  · exact fun i => Real.log_nonneg (by exact_mod_cast (h i).pos)
  · intro i; apply le_of_eq; ring

lemma Scroll.Good.mild {X : Frame ι} {p : Scroll m d X} (h : p.Good) :
    ∃ e a : ι → ℝ, m.Mild (fun i => e i / m.eps i) ∧ m.Mild (fun i => a i / d i) ∧
      ∀ᶠ i in m.U, (p.pp i).gen.Small (e i) (a i) := by
  obtain ⟨_, _, hn, ha, h⟩ := h
  obtain ⟨_, he, hh⟩ := Carded.mild h p.rad hn
  exact ⟨_, _, he, ha.mild, .of_forall hh⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
