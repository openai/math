module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rounded rescaling of finite cyclic groups

Map a residue to the floor of its representative times the ratio of the moduli.
Addition incurs a single carry, and round-trip rescaling with integer multiplication
has a bounded error.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory

section

variable {n : ℕ} (m : ℕ)

/-- Round on the way from source to target. -/
def rescaleZMod (x : ZMod n) : ZMod m :=
  ↑⌊(m : ℝ) / n * x.val⌋

@[simp] lemma rescaleZMod_zero : rescaleZMod m (0 : ZMod n) = 0 := by simp [rescaleZMod]

variable [NeZero n]

lemma rescaleZMod_intCast (a : ℤ) :
    rescaleZMod m (a : ZMod n) = ↑⌊(m : ℝ) / n * a⌋ := by
  let q := a / (n : ℤ)
  have e : ((a : ZMod n).val : ℝ) = a - (n : ℝ) * q := by
    exact_mod_cast (ZMod.val_intCast (n := n) a).trans
      (eq_sub_of_add_eq (Int.emod_add_mul_ediv a n))
  rw [rescaleZMod, e, mul_sub, ← mul_assoc, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
  rw_mod_cast [Int.floor_sub_intCast]
  simp

lemma rescaleZMod_carry (x y : ZMod n) :
    ∃ d ∈ Finset.Icc (0 : ℤ) 1,
      (d : ZMod m) = rescaleZMod m (x + y) - (rescaleZMod m x + rescaleZMod m y) := by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
  let a : ℝ := (m : ℝ) / n * x
  let b : ℝ := (m : ℝ) / n * y
  refine ⟨⌊a+b⌋ - (⌊a⌋+⌊b⌋), Finset.mem_Icc.mpr ?_, ?_⟩
  · have := Int.le_floor_add a b
    have := Int.le_floor_add_floor a b
    omega
  rw [← Int.cast_add, rescaleZMod_intCast, rescaleZMod_intCast, rescaleZMod_intCast]
  rw [Int.cast_add, mul_add, Int.cast_sub, Int.cast_add]

/-- A polynomial-sized scalar can spread rounding error, but it is
still confined to low digits. -/
lemma rescaleZMod_mul_error [NeZero m] (t : ℤ) (x : ZMod n) :
    ∃ d : ℤ, |(d : ℝ)| ≤ 1 + (n : ℝ) / m * |(t : ℝ)| ∧
      (d : ZMod n) = rescaleZMod n ((t : ZMod m) * rescaleZMod m x) - (t : ZMod n) * x := by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  rw [rescaleZMod_intCast, ← Int.cast_mul, rescaleZMod_intCast]
  let r : ℝ := (m : ℝ) / n * x
  let s : ℝ := (n : ℝ) / m * ((t : ℝ) * ⌊r⌋)
  rw [Int.cast_mul]
  refine ⟨⌊s⌋ - t*x, ?_, by rw [Int.cast_sub, Int.cast_mul]⟩
  have hm : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have round (z : ℝ) : |(⌊z⌋ : ℝ) - z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le z, Int.lt_floor_add_one z]
  rw [Int.cast_sub, Int.cast_mul]
  apply (abs_sub_le _ s _).trans
  refine add_le_add (round _) ?_
  have he : (t : ℝ) * x = (n : ℝ) / m * ((t : ℝ) * r) := by
    unfold r; field_simp
  rw [he]
  unfold s
  rw [← mul_sub, ← mul_sub, ← mul_assoc, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg hn.le hm.le)]
  exact mul_le_of_le_one_right (by positivity) (round _)

end

end OAI.NumberTheory
