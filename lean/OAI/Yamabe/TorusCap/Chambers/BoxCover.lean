module

public import OAI.Yamabe.TorusCap.Chambers.WallComparisons
import OAI.Yamabe.Monopole.CharacterIdentities

/-!
A tree of integer bounds on the weights certifies a chamber cover of the angle box.
-/

namespace OAI

@[expose] public section

namespace Yamabe.TorusCap.Chambers.Certificate
open Yamabe.Monopole

inductive Tree (α : Type)
  | fork (w : Weight) (n : ℤ) (ge le : Tree α)
  | add (w : Weight) (n : ℤ) (args : List Weight) (next : Tree α)
  | leaf (i : α)

namespace Tree

/-- Box bound (rounded down to integer). -/
def box (v : Fin 4 → ℤ) : ℤ :=
  (2 * min (v 0) 0 + 2 * min (v 1) 0 + min (v 2) 0 + min (v 3) (-v 3)) / 4

def start : Floors := fun w => box w.coeff

/-- Sum the bounds for the list of weights and add box bound for what is left. -/
def bound (f : Floors) : List Weight → (Fin 4 → ℤ) → ℤ
  | [], v => box v
  | w :: ws, v => f w + bound f ws (fun i => v i - w.coeff i)

def put (f : Floors) (w : Weight) (n : ℤ) : Floors :=
  fun u => if sameWeight u w then n else f u

variable {α : Type}

def check (s : α → Sample) : Floors → Tree α → Bool
  | f, .fork w n ge le =>
      check s (put f w n) ge && check s (put f w.flip (-n)) le
  | f, .add w n args next =>
      n ≤ bound f args w.coeff && check s (put f w n) next
  | f, .leaf i =>
      allWeights (fun w => (s i).floors w ≤ f w)

/-! ## Bounding by the box -/

private theorem interval {x m : ℝ} (hx : x ∈ Set.Icc 0 (m / 4)) (a : ℝ) :
    m * min a 0 ≤ 4 * (a * x) := by
  rcases le_total a 0 with ha | ha
  · rw [min_eq_left ha]
    linarith only [mul_le_mul_of_nonpos_left hx.2 ha]
  · rw [min_eq_right ha, mul_zero]
    exact mul_nonneg (by norm_num) (mul_nonneg ha hx.1)

private theorem half {x : ℝ} (hx : x ∈ Set.Icc 0 (1 / 2)) (a : ℝ) :
    2 * min a 0 ≤ 4 * (a * x) :=
  interval (by rwa [show (2 : ℝ) / 4 = 1 / 2 by norm_num]) _

private theorem centered {x : ℝ} (hx : |x| ≤ 1 / 4) (a : ℝ) :
    min a (-a) ≤ 4 * (a * x) := by
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  rcases le_total a 0 with ha | ha
  · exact le_trans (min_le_left ..) (by linarith only [mul_le_mul_of_nonpos_left hr ha])
  · exact le_trans (min_le_right ..) (by linarith only [mul_le_mul_of_nonneg_left hl ha])

private theorem of_round_down {m : ℤ} {x : ℝ} (h : m ≤ 4 * x) :
    ((m / 4 : ℤ) : ℝ) ≤ x := by
  have h' : (4 : ℝ) * ((m / 4 : ℤ) : ℝ) ≤ m := by
    exact_mod_cast (show 4 * (m / 4) ≤ m by omega)
  linarith only [h, h']

variable {t : TorusAngles}

theorem box_le (ht : t ∈ smallBox) (v : Fin 4 → ℤ) :
    box v ≤ TorusAngles.pairing v t := by
  apply of_round_down
  obtain ⟨ha, hb, hc, hd⟩ := smallBox_iff.mp ht
  simp [TorusAngles.pairing, Fin.sum_univ_four]
  linarith only [half ha (v 0), half hb (v 1), interval hc (v 2), centered hd (v 3)]

/-! ## Correctness induction -/

def Holds (t : TorusAngles) (f : Floors) : Prop := ∀ w : Weight, f w ≤ w.eval t

variable {f : Floors}

theorem holds_put (hf : Holds t f) {w : Weight} {n : ℤ} (h : n ≤ w.eval t) :
    Holds t (put f w n) := by
  intro u
  by_cases hu : u = w
  · subst u; simpa [put, sameWeight_true] using h
  · simpa [put, sameWeight_true, hu] using hf u

theorem bound_le (ht : t ∈ smallBox) (hf : Holds t f) (args : List Weight) (v : Fin 4 → ℤ) :
    bound f args v ≤ TorusAngles.pairing v t := by
  induction args generalizing v with
  | nil => exact box_le ht v
  | cons w ws ih =>
    rw [bound, Int.cast_add]
    refine (add_le_add (hf w) (ih _)).trans (le_of_eq ?_)
    simp [Weight.eval, TorusAngles.pairing, sub_mul, Finset.sum_sub_distrib]

theorem cover_of_check (q : Tree α) (s : α → Sample) (hs : ∀ i, (s i).inside = true)
    (h : q.check s f = true) (ht : t ∈ smallBox) (hf : Holds t f) :
    ∃ i, t ∈ ((s i).chamber (hs i)).cell := by
  induction q generalizing f with
  | fork w n _ _ ih jh =>
    rw [check, Bool.and_eq_true] at h
    rcases le_total (n : ℝ) (w.eval t) with hn | hn
    · exact ih h.1 (holds_put hf hn)
    · refine jh h.2 (holds_put hf ?_)
      rwa [Weight.eval_flip, neg_apply, Int.cast_neg, neg_le_neg_iff]
  | add w n args _ ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ih h.2 (holds_put hf ((Int.cast_le.mpr h.1).trans (bound_le ht hf args w.coeff)))
  | leaf i =>
    simp only [check, allWeights_true, decide_eq_true_eq] at h
    exact ⟨i, cell_of_lower _ ht.1 (fun w => (Int.cast_le.mpr (h w)).trans (hf w))⟩

theorem covers_box (q : Tree α) (s : α → Sample) (hs : ∀ i, (s i).inside = true)
    (h : q.check s start = true) (ht : t ∈ smallBox) :
    ∃ i, t ∈ ((s i).chamber (hs i)).cell :=
  q.cover_of_check s hs h ht (fun w => box_le ht w.coeff)

end Tree
end Yamabe.TorusCap.Chambers.Certificate

end

end OAI
