/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Riser

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open NSA Growth ScaleSeq EC Igneous

/-! Elementary telescope, including an unbounded last digit
    and the error of replacing the digits by the real last-digit proxy. -/

namespace Index

def carry (b d : ℕ) (z : ℤ) (i : ℕ) : ℤ :=
  if i ≤ d then ⌊(z : ℝ) / (b : ℝ)^i⌋ else 0

def digit (b d : ℕ) (z : ℤ) (i : ℕ) : ℤ :=
  carry b d z i - b * carry b d z (i+1)

theorem play (b d D : ℕ) (hd : d ≤ D) (μ : Fin (D+1) → ℕ)
    (h : ∀ i, i.val ≤ d → μ i = b^i.val) (z : ℤ) :
    ∑ i : Fin (D+1), (μ i : ℤ) * digit b d z i.val = z := by
  let c (i : ℕ) : ℤ := (b : ℤ)^i * carry b d z i
  have e (i) : (μ i : ℤ) * digit b d z i.val = c i.val - c (i.val+1) := by
    unfold digit c
    by_cases hi : i.val ≤ d
    · rw [h i hi, Nat.cast_pow, pow_succ]; ring
    · simp [carry, hi, show ¬ i.val+1 ≤ d by omega]
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun i => c i - c (i+1)), Finset.sum_range_sub']
  simp [c,carry,show ¬ D+1 ≤ d by omega]

theorem error (b d : ℕ) (hb : (1 : ℝ) ≤ b) (z : ℤ) (i : ℕ)
    [Decidable (i = d)] [Decidable (d = 0)] :
    |(digit b d z i : ℝ) - (if i = d then z / (b : ℝ)^d else 0)| ≤
      if d = 0 then 0 else (b : ℝ) := by
  rcases lt_trichotomy i d with h|rfl|h
  · rw [ite_eq_right h.ne,ite_eq_right (by omega),sub_zero,digit,carry,carry,
      ite_eq_left h.le,ite_eq_left (show i+1 ≤ d by omega)]
    push_cast
    let x := (z : ℝ) / (b : ℝ)^i
    let y := (z : ℝ) / (b : ℝ)^(i+1)
    have bp : (0 : ℝ) < b := by linarith
    have yx : b * y = x := by unfold y x; rw [pow_succ]; field_simp
    apply abs_le.mpr
    constructor
    · linarith [Int.lt_floor_add_one x, mul_le_mul_of_nonneg_left (Int.floor_le y) bp.le]
    · linarith [Int.floor_le x, mul_lt_mul_of_pos_left (Int.lt_floor_add_one y) bp]
  · simp only [ite_true,digit,carry,ite_eq_left le_rfl,ite_eq_right (show ¬ i+1 ≤ i by omega),
      mul_zero,sub_zero]
    split
    · subst i; simp
    · set x := (z : ℝ) / (b : ℝ)^i
      rw [abs_le]; constructor <;> linarith [Int.lt_floor_add_one x,Int.floor_le x]
  · simp only [digit,carry,ite_eq_right h.not_ge, ite_eq_right (show ¬ i+1 ≤ d by omega),
      ite_eq_right h.ne', mul_zero,sub_zero, Int.cast_zero, abs_zero]
    split <;> linarith

end Index

/-- Digits on the strings. -/
@[internal] def plait (E : Env) (q : ℝˢ) (z : ℤˢ) (r : Rung E) : ℤˢ :=
  ★[b := radix E, d := peak E q 0](Index.digit b d z r.val)

/-- Collapse the strings. -/
@[internal] def unplait (E : Env) (q : ℝˢ) (v : Rung E ⟶ᵢ ℤˢ) : ℤˢ :=
  ★[μ := opack (ratio E q)](∑ i, (μ i : ℤ) * v i)

theorem unplait_plait (E : Env) {q} (hq : 0 < q) (z) :
    unplait E q (opack (plait E q z)) = z := by
  have hd := peak_le E q 0
  have e (r : Rung E) (h : hval r ≤ peak E q 0) : ratio E q r = octave E (hval r) := by
    rw [ratio,ite_eq_left (emit_prefix hq h (emit_peak ..))]
  standardize with hd e; exact Index.play _ _ _ hd _ e _

open Classical

/-- Error per digit relative to real last-digit proxy. -/
@[internal] def burr (E : Env) (q : ℝˢ) (z : ℤˢ) (r : Rung E) : ℝˢ :=
  plait E q z r - (if hval r = peak E q 0 then (z : ℝˢ) / octave E (peak E q 0) else 0)

theorem burr_bound (E : Env) (q z r) :
    |burr E q z r| ≤ if peak E q 0 = 0 then 0 else primeBase E := by
  unfold burr; rw [octave_cast]
  have hb : 1 ≤ primeBase E := by trop
  standardize with hb; exact @Index.error _ _ hb _ _ (propDecidable _) (propDecidable _)

theorem burr_literal {E q} (hq : Literal E q) (z r) : burr E q z r = 0 := by
  have h := burr_bound E q z r
  rw [ite_eq_left hq.peak_zero] at h
  simpa using h

theorem burr_mod (E : Env) (g : Scale) (q z r) :
    g.Mod (burr E q z r) := by
  have he := burr_bound E q z r
  split at he <;> trop

theorem unplait_cast (E : Env) (q v) :
    (unplait E q v : ℝˢ) = hsum (fun r => (ratio E q r : ℝˢ) * v r) := by
  standardize
  rw [FMeasure.eval_count]
  push_cast
  congr! 2

end OAI.NumberTheory.RankCircuits.Harp
