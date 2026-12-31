module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Dyadic cyclic grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

abbrev Digit (n : ℕ) := ZMod (2^n)

namespace Digit

def N (n : ℕ) : ℝ := 2 ^ n

variable {n : ℕ}

lemma N_pos (n : ℕ) : 0 < N n := by unfold N; positivity

lemma one_le_N (n : ℕ) : 1 ≤ N n := one_le_pow₀ (by norm_num)

lemma N_add (m n : ℕ) : N (m+n) = N m * N n := pow_add ..

@[simp] lemma card (n : ℕ) : Fintype.card (Digit n) = 2^n := ZMod.card _

def toReal (d : Digit n) : ℝ := d.val / N n

def floor (n : ℕ) (x : ℝ) : Digit n := ⌊N n * x⌋

lemma toReal_nonneg (d : Digit n) : 0 ≤ d.toReal :=
  div_nonneg (by positivity) (N_pos _).le

lemma toReal_lt_one (d : Digit n) : d.toReal < 1 := by
  apply (div_lt_one (N_pos _)).mpr
  unfold N
  exact_mod_cast ZMod.val_lt d

@[simp] lemma toReal_zero : (0 : Digit n).toReal = 0 := by simp [toReal]


lemma N_mul_toReal (d : Digit n) : N n * d.toReal = d.val :=
  mul_div_cancel₀ _ (N_pos _).ne'

@[simp] lemma floor_zero : floor n 0 = 0 := by simp [floor]

lemma floor_add_toReal (x : ℝ) (d : Digit n) :
    floor n (x + d.toReal) = floor n x + d := by
  simp only [floor, mul_add, N_mul_toReal, Int.floor_add_natCast, Int.cast_add,
    Int.cast_natCast, ZMod.natCast_zmod_val]

@[simp] lemma floor_toReal (d : Digit n) : floor n d.toReal = d := by
  simpa using floor_add_toReal 0 d

lemma toReal_injective : Function.Injective (@toReal n) :=
  Function.LeftInverse.injective floor_toReal

lemma floor_add_intCast (x : ℝ) (k : ℤ) : floor n (x + k) = floor n x := by
  have h : N n * k = (((2^n : ℤ)*k : ℤ) : ℝ) := by simp [N]
  have h' : (2 : Digit n)^n = 0 := by
    exact_mod_cast ZMod.natCast_self (2^n)
  unfold floor
  rw [mul_add, h, Int.floor_add_intCast, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat, h', zero_mul, add_zero]

lemma floor_fract (x : ℝ) : floor n (Int.fract x) = floor n x := by
  simpa using floor_add_intCast (n := n) (Int.fract x) ⌊x⌋ |>.symm


lemma N_mul_toReal_floor_of_nonneg {x : ℝ} (h : 0 ≤ x) (h' : x < 1) :
    N n * (floor n x).toReal = ⌊N n * x⌋ := by
  rw [N_mul_toReal]
  have h0 : 0 ≤ ⌊N n * x⌋ := Int.floor_nonneg.mpr (mul_nonneg (N_pos _).le h)
  have h1 : ⌊N n * x⌋ < ((2^n : ℕ) : ℤ) := by
    rw [Int.floor_lt]
    simpa [N] using mul_lt_mul_of_pos_left h' (N_pos n)
  have h2 : ((floor n x).val : ℤ) = ⌊N n * x⌋ :=
    (ZMod.val_intCast _).trans (Int.emod_eq_of_lt h0 h1)
  exact_mod_cast h2

lemma toReal_floor (x : ℝ) :
    (floor n x).toReal = Int.fract x - Int.fract (N n * x) / N n := by
  have h := N_mul_toReal_floor_of_nonneg (n := n) (Int.fract_nonneg x) (Int.fract_lt_one x)
  rw [floor_fract] at h
  have h' : N n * Int.fract x = N n * x - (((2^n : ℤ)*⌊x⌋:ℤ) : ℝ) := by
    rw [Int.fract, mul_sub]
    simp [N]
  field_simp [(N_pos n).ne']
  rw [mul_comm, h, h', Int.floor_sub_intCast]
  unfold Int.fract
  push_cast
  unfold N
  ring


lemma toReal_add (a b : Digit n) :
    toReal (a + b) = Int.fract (a.toReal + b.toReal) := by
  have h : floor n (a.toReal + b.toReal) = a+b := by rw [floor_add_toReal, floor_toReal]
  rw [← h, toReal_floor, mul_add, N_mul_toReal, N_mul_toReal, ← Nat.cast_add,
    Int.fract_natCast, zero_div, sub_zero]

lemma toReal_sub (a b : Digit n) :
    toReal (a - b) = Int.fract (a.toReal - b.toReal) := by
  have h : floor n (a.toReal - b.toReal) = a-b := by
    rw [eq_sub_iff_add_eq, ← floor_add_toReal, sub_add_cancel, floor_toReal]
  rw [← h, toReal_floor, mul_sub, N_mul_toReal, N_mul_toReal, Int.fract_sub_natCast,
    Int.fract_natCast, zero_div, sub_zero]

lemma toReal_neg (a : Digit n) : toReal (-a) = Int.fract (-a.toReal) := by
  simpa using toReal_sub 0 a

variable {c f : ℕ}

def join (x : Digit c × Digit f) : Digit (c+f) := floor _ (x.1.toReal + x.2.toReal / N c)

lemma floor_pair (x : Digit c) (y : Digit f) :
    floor c (x.toReal + y.toReal / N c) = x := by
  unfold floor
  rw [mul_add, N_mul_toReal, mul_div_cancel₀ _ (N_pos _).ne', add_comm, Int.floor_add_natCast,
    Int.floor_eq_zero_iff.mpr ⟨toReal_nonneg y, toReal_lt_one y⟩, zero_add,
    Int.cast_natCast, ZMod.natCast_zmod_val]


private lemma join_spec (x : Digit c × Digit f) :
    toReal (join x) = x.1.toReal + x.2.toReal / N c := by
  set z := x.1.toReal + x.2.toReal / N c
  have hc : N c * z = x.1.val + x.2.toReal := by
    rw [show z = _ + _ from rfl, mul_add, N_mul_toReal, mul_div_cancel₀ _ (N_pos _).ne']
  have h0 : 0 ≤ z :=
    add_nonneg (toReal_nonneg _) (div_nonneg (toReal_nonneg _) (N_pos _).le)
  have h1 : z < 1 := by
    apply (mul_lt_mul_iff_right₀ (N_pos c)).mp
    rw [hc, mul_one]
    refine (add_lt_add_right (toReal_lt_one _) _).trans_le ?_
    unfold N
    exact_mod_cast ZMod.val_lt x.1
  have hf : N (c+f) * z = ((2^f * x.1.val + x.2.val : ℕ) : ℝ) := by
    rw [N_add, mul_comm (N c), mul_assoc, hc, mul_add, N_mul_toReal]
    push_cast
    rfl
  change (floor _ z).toReal = _
  rw [toReal_floor, hf, Int.fract_natCast, zero_div, sub_zero,
    Int.fract, Int.floor_eq_zero_iff.mpr ⟨h0,h1⟩, Int.cast_zero, sub_zero]

lemma join_bijective : Function.Bijective (@join c f) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_, by simp [pow_add]⟩
  intro x y h
  have h' := congrArg toReal h
  rw [join_spec, join_spec] at h'
  have h1 := congrArg (floor c) h'
  rw [floor_pair, floor_pair] at h1
  rw [h1, add_right_inj, div_left_inj' (N_pos _).ne'] at h'
  exact Prod.ext h1 (toReal_injective h')


def merge (c f : ℕ) : Digit c × Digit f ≃ Digit (c+f) := Equiv.ofBijective _ join_bijective

lemma toReal_merge (x : Digit c × Digit f) :
    (merge c f x).toReal = x.1.toReal + x.2.toReal / N c := join_spec x

end Digit
end OAI.NumberTheory.Langlands.GaloisReciprocity
