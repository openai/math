module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Contractions

/-!
# Quasilinearization of limit states

The bracket pairs two increments using squared distances. Comparable
increases have nonnegative pairing.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)]
variable [∀ i, Alphabet (X i)]

/-- Polarization on two increments a→b and c→d. -/
@[expose] def bracket (a b c d : LimitState B X) : RealGerm B.U :=
  (sq a d + sq b c - sq a c - sq b d) / 2

theorem bracket_rep (a b c d : LimitState B X) :
    bracket a b c d =
      B.eval (fun i => CAT.cross (a.rep i) (b.rep i) (c.rep i) (d.rep i)) := by
  simp only [CAT.cross, Scale.eval_div_const, Scale.eval_sub, Scale.eval_add,
    map_ofNat, bracket, sq, StateFamily.sq]

theorem bracket_comm (a b c d : LimitState B X) :
    bracket a b c d = bracket c d a b := by
  rw [bracket_rep, bracket_rep]
  exact B.eval_congr (Eventually.of_forall fun _ => CAT.cross_symm ..)

@[simp] theorem bracket_self (a b : LimitState B X) : bracket a b a b = sq a b := by
  rw [bracket_rep]
  simp only [CAT.cross_self, sq, StateFamily.sq]

@[simp] theorem bracket_base (a b c : LimitState B X) : bracket a b c c = 0 := by
  rw [bracket]
  ring

@[simp] theorem bracket_base' (a b c : LimitState B X) : bracket a a b c = 0 := by
  rw [bracket_comm, bracket_base]

theorem bracket_add (a b c d e : LimitState B X) :
    bracket a b c e + bracket a b e d = bracket a b c d := by
  simp only [bracket_rep, ← Scale.eval_add]
  exact B.eval_congr (Eventually.of_forall fun _ => (CAT.cross_add ..).symm)

theorem bracket_add' (a b c d e : LimitState B X) :
    bracket a e c d + bracket e b c d = bracket a b c d := by
  rw [bracket_comm a e, bracket_comm e b, bracket_add, bracket_comm]

theorem bracket_neg (a b c d : LimitState B X) :
    -bracket a b c d = bracket a b d c := by
  rw [neg_eq_iff_add_eq_zero, bracket_add, bracket_base]

theorem bracket_neg' (a b c d : LimitState B X) :
    -bracket a b c d = bracket b a c d := by
  rw [bracket_comm, bracket_neg, bracket_comm]

theorem bracket_square (a b c : LimitState B X) :
    sq a c = sq a b + sq b c + 2 * bracket a b b c := by
  rw [bracket, sq_self]
  ring

theorem bracket_shift (a b c : LimitState B X) (s : ℝ) :
    bracket a b c (shift c s) =
      algebraMap ℝ _ s * (length b - length a) := by
  rw [bracket_comm, bracket, sq_shift, sq_shift]
  ring

theorem bracket_unshift (a b c : LimitState B X) (s : ℝ) :
    bracket a b (shift c (-s)) c =
      algebraMap ℝ _ s * (length b - length a) := by
  rw [← bracket_neg, bracket_shift, map_neg, neg_mul, neg_neg]

/-- IntervalContraction CN. -/
theorem sq_intervalContraction (a b c d : LimitState B X) (t : I) :
    sq (geo a c t) (geo b d t) ≤
      (1 - algebraMap ℝ _ t) ^ 2 * sq a b +
      algebraMap ℝ _ t ^ 2 * sq c d +
      2 * (1 - algebraMap ℝ _ t) * algebraMap ℝ _ t * bracket a b c d := by
  rw [← (a.represents.geo c.represents t).sq_eq (b.represents.geo d.represents t), bracket_rep]
  simpa only [sq, StateFamily.sq, StateFamily.geo, Scale.eval_add, Scale.eval_const_mul, map_pow, map_sub,
    map_mul, map_one, map_ofNat] using B.eval_mono (Eventually.of_forall fun i =>
    CAT.cn_joint (a.rep i) (b.rep i) (c.rep i) (d.rep i) t)

theorem bracket_young (a b c d : LimitState B X) (r : ℝ) :
    2 * algebraMap ℝ _ r * bracket a b c d ≤ algebraMap ℝ _ r ^ 2 * sq a b + sq c d := by
  rw [bracket_rep, ← map_ofNat (algebraMap ℝ (RealGerm B.U)) 2, ← map_mul, ← map_pow]
  simp only [sq, StateFamily.sq, ← Scale.eval_const_mul, ← Scale.eval_add]
  apply B.eval_mono
  filter_upwards with i
  generalize a.rep i = x, b.rep i = y, c.rep i = z, d.rep i = w
  have h : r * CAT.cross x y z w ≤ |r| * (dist x y * dist z w) :=
    (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact CAT.abs_cross_le ..)
  linear_combination 2*h + sq_nonneg (|r| * dist x y - dist z w) +
    (dist x y)^2 * sq_abs r

theorem bracket_le (a b c d : LimitState B X) :
    2 * bracket a b c d ≤ sq a b + sq c d := by
  simpa using bracket_young a b c d 1

theorem sq_quad (a b c d : LimitState B X) :
    sq a d + sq b c ≤ sq a c + sq b d + sq a b + sq c d := by
  have h := bracket_le a b c d
  rw [bracket] at h
  linear_combination h

variable {a b c d : LimitState B X} {s : ℝ}

/-- Monge inequality. -/
theorem sq_monge (h : a ≤ b) (k : c ≤ d) :
    sq a c + sq b d ≤ sq a d + sq b c := by
  simpa only [inf_eq_left.mpr h, sup_eq_right.mpr h, inf_eq_right.mpr k,
    sup_eq_left.mpr k] using sq_compare a d b c

theorem bracket_nonneg (h : a ≤ b) (k : c ≤ d) : 0 ≤ bracket a b c d := by
  rw [bracket, sub_sub]
  exact div_nonneg (sub_nonneg.mpr (sq_monge h k)) zero_le_two

theorem bracket_mono (h : a ≤ b) (k : c ≤ d) (e : LimitState B X) :
    bracket a b e c ≤ bracket a b e d := by
  rw [← bracket_add a b e d c]
  exact le_add_of_nonneg_right (bracket_nonneg h k)

theorem bracket_anti (h : a ≤ b) (k : c ≤ d) (e : LimitState B X) :
    bracket a b d e ≤ bracket a b c e := by
  rw [← bracket_add a b c e d]
  exact le_add_of_nonneg_left (bracket_nonneg h k)

theorem sq_via (h : a ≤ b) (k : b ≤ c) : sq a b + sq b c ≤ sq a c := by
  rw [bracket_square a b c]
  exact le_add_of_nonneg_right (mul_nonneg zero_le_two (bracket_nonneg h k))

theorem sq_mono (h : a ≤ b) (k : b ≤ c) : sq a b ≤ sq a c :=
  (le_add_of_nonneg_right (sq_ge_zero ..)).trans (sq_via h k)

theorem sq_anti (h : a ≤ b) (k : b ≤ c) : sq b c ≤ sq a c :=
  (le_add_of_nonneg_left (sq_ge_zero ..)).trans (sq_via h k)

theorem bracket_le_of_shift (h : a ≤ b) (k : d ≤ shift c s) :
    bracket a b c d ≤ algebraMap ℝ _ s * D b a :=
  (bracket_mono h k c).trans_eq (by rw [bracket_shift, D_of_le h])

theorem sq_le_of_shift (h : a ≤ b) (k : b ≤ shift a s) :
    sq a b ≤ algebraMap ℝ _ s * D b a := by
  rw [← bracket_self]
  exact bracket_le_of_shift h k

theorem bracket_le_D (a b : LimitState B X) (h : c ≤ d) (k : d ≤ shift c s) :
    bracket a b c d ≤ algebraMap ℝ _ s * D b a := by
  rw [bracket_comm]
  refine (bracket_mono h (show b ≤ b ⊔ a from le_sup_left) a).trans ?_
  rw [bracket_comm, ← D_sup_left_of_le (le_refl a) b]
  exact bracket_le_of_shift le_sup_right k

/-! Diamonds -/

/-- Opposite sides have equal length squared. -/
theorem sq_opposite (a b : LimitState B X) :
    sq b (a ⊔ b) = sq (a ⊓ b) a := by
  apply le_antisymm
  · simpa using sq_sup_left (a ⊓ b) a b
  · rw [sup_comm, inf_comm]
    simpa using sq_inf_left b (b ⊔ a) a

theorem sq_via_inf (a b : LimitState B X) :
    sq a b = sq (a ⊓ b) a + sq (a ⊓ b) b := by
  apply le_antisymm
  · have h := sq_monge (inf_le_left (a := a) (b := b)) (inf_le_right (a := a) (b := b))
    rw [sq_self, zero_add, add_comm, sq_comm a (a ⊓ b)] at h
    exact h
  · have h := sq_compare a b b b
    rw [inf_idem, sup_idem, sq_comm (a ⊔ b), sq_opposite, sq_self, add_zero, add_comm] at h
    exact h

theorem sq_via_sup (a b : LimitState B X) :
    sq a b = sq a (a ⊔ b) + sq b (a ⊔ b) := by
  rw [sq_opposite, sup_comm, sq_opposite, inf_comm b, add_comm, ← sq_via_inf]

theorem sq_diagonal (a b : LimitState B X) : sq (a ⊓ b) (a ⊔ b) = sq a b := by
  apply le_antisymm
  · have h := sq_quad (a ⊓ b) a b (a ⊔ b)
    linear_combination h - sq_via_inf a b - sq_via_sup a b
  · rw [sq_via_inf a b, ← sq_opposite, add_comm]
    exact sq_via inf_le_right le_sup_right

theorem bracket_inf (a b : LimitState B X) : bracket (a ⊓ b) a (a ⊓ b) b = 0 := by
  rw [bracket, sq_self, sq_via_inf a b, sq_comm a]
  ring

theorem bracket_sup (a b : LimitState B X) : bracket a (a ⊔ b) b (a ⊔ b) = 0 := by
  rw [bracket, sq_self, sq_via_sup a b, sq_comm (a ⊔ b)]
  ring
