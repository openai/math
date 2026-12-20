module

public import OAI.NumberTheory.RankCircuits.Cash.ParseLemmas

/-!
# Three-way sign domains (for lcash)

Represent restrictions as 3-bit masks. Also operations for certifying
propagation through finite relations presented as unions of boxes.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Cash.L

open Proof

attribute [local instance] Setup.f Setup.o

universe u

variable {K : Type u} [Setup K]
local instance : IsStrictOrderedRing K := Setup.h

/-- Sign index (positive/negative/zero). -/
noncomputable def sn (x : K) : Nat := if 0 < x then 0 else if x < 0 then 1 else 2

def D (x : K) (d : Nat) : Prop := d.testBit (sn x) = true

def subMask (a b : Nat) : Bool := a &&& b == a

theorem subMask_bit {a b : Nat} (h : subMask a b) (i : Nat)
    (ha : a.testBit i) : b.testBit i := by
  have e := congrArg (·.testBit i) (eq_of_beq h)
  simpa [ha] using e

theorem weaken (x : K) (a b : Nat) (h : subMask a b) (ha : D x a) : D x b :=
  subMask_bit h _ ha

theorem topD (x : K) : D x 7 := by
  unfold D sn
  split_ifs <;> rfl

theorem botD (x : K) (h : D x 0) : False := by simp [D] at h

theorem intersect (x : K) (a b : Nat) (ha : D x a) (hb : D x b) : D x (a &&& b) := by
  unfold D at *
  simp [ha, hb]

theorem refute (x : K) (a : Nat) (h : D x a → False) : D x (7 ^^^ a) := by
  have t := topD x
  unfold D at *
  simp [t, Bool.eq_false_iff.mpr h]

def maskOf : Kind → Nat
  | .eq => 4
  | .gt => 1
  | .ge => 5

theorem holds_mask (k : Kind) (x : K) : Holds k x ↔ D x (maskOf k) := by
  unfold D sn
  rcases lt_trichotomy 0 x with p | e | n
  · cases k <;> simp [maskOf, Holds, p, p.le, ne_of_gt p]
  · subst x
    cases k <;> simp [maskOf, Holds] <;> rfl
  · cases k <;> simp [maskOf, Holds, n, not_lt_of_gt n, not_le_of_gt n, ne_of_lt n] <;> rfl

theorem unpackD (x : K) (k : Kind) (h : D x (maskOf k)) : Holds k x :=
  (holds_mask k x).2 h
theorem packD (x : K) (k : Kind) (h : Holds k x) : D x (maskOf k) :=
  (holds_mask k x).1 h

/-- swap the positive and negative bits in a mask -/
@[inline] def swapD (d : Nat) : Nat :=
  (if d.testBit 1 then 1 else 0) ||| (if d.testBit 0 then 2 else 0) |||
  (if d.testBit 2 then 4 else 0)

theorem posScaleD (x y c : K) (d : Nat)
    (p : Holds .gt c) (e : MulOK x c y) (h : D x d) : D y d := by
  change 0 < c at p
  unfold D sn at *
  unfold MulOK at e
  subst y
  have g : x*c < 0 ↔ x < 0 := by simpa using (mul_lt_mul_iff_of_pos_right p (b := x) (c := 0))
  simpa [mul_pos_iff_of_pos_right p, g] using h

theorem negD (x y : K) (d : Nat) (e : AddOK x y z) (h : D x d) : D y (swapD d) := by
  have e' : -x = y := neg_eq_of_add_eq_zero_right e
  subst y
  unfold D sn at *
  unfold swapD
  rcases lt_trichotomy 0 x with p | g | n
  · simp [p, not_lt_of_gt p] at h ⊢
    simp [h]
    exact .inl (.inr rfl)
  · subst x
    simp at h ⊢
    simp [h]
    exact .inr rfl
  · simp [n, not_lt_of_gt n] at h ⊢
    simp [h]

/-- For each sign, allowed cases as a bitset. -/
structure Row where
  p : Nat
  n : Nat
  z : Nat
deriving Inhabited

namespace Row

/-- Cases not ruled out by sign domain d. -/
def casesFor (r : Row) (d : Nat) :=
  (if d.testBit 0 then r.p else 0) |||
  (if d.testBit 1 then r.n else 0) |||
  (if d.testBit 2 then r.z else 0)

/-- Cases allowed by the exact sign. -/
noncomputable def obs (r : Row) (x : K) :=
  if 0 < x then r.p
  else if x < 0 then r.n
  else r.z

def Below (a b : Nat) : Prop := ∀ i, a.testBit i → b.testBit i

theorem obsBelow (r : Row) (x : K) (d : Nat) (h : D x d) :
    Below (obs r x) (casesFor r d) := by
  unfold D sn at h
  unfold obs
  intro i hi
  split_ifs at h hi <;> simp only [casesFor, h, ↓reduceIte, Nat.testBit_or, hi] <;> simp

theorem step {a b c d} (h : Below a b) (g : Below c d) : Below (a &&& c) (b &&& d) := by
  intro i
  simp only [Nat.testBit_and, Bool.and_eq_true]
  exact fun ⟨e,f⟩ => ⟨h i e,g i f⟩

theorem done {a b} (hne : a ≠ 0) (h : Below a b) (k : b == 0) : False := by
  apply hne
  apply Nat.eq_of_testBit_eq
  intro i
  specialize h i
  simp [eq_of_beq k] at h
  simp [h]

end Row

namespace Product

/-
Sign product in 6 cases:
left zero, right zero, ++, +-, -+, --.
-/

def left : Row := ⟨14, 50, 3⟩
def right : Row := ⟨21, 41, 3⟩
def out : Row := ⟨36, 24, 3⟩

theorem sat (x y : K) :
    left.obs x &&& right.obs y &&& out.obs (x*y) ≠ 0 := by
  unfold Row.obs
  rcases lt_trichotomy 0 x with a | a | a
  · rw [ite_eq_left a]
    rcases lt_trichotomy 0 y with b | b | b
    · rw [ite_eq_left b, ite_eq_left (mul_pos a b)]
      decide
    · subst y; rw [mul_zero]
      simp only [lt_self_iff_false, ↓reduceIte]
      decide
    · have c := mul_neg_of_pos_of_neg a b
      rw [ite_eq_right (not_lt_of_gt b), ite_eq_left b, ite_eq_right (not_lt_of_gt c), ite_eq_left c]
      decide
  · subst x
    rw [zero_mul]
    simp only [lt_self_iff_false, ↓reduceIte]
    split_ifs <;> decide
  · rw [ite_eq_right (not_lt_of_gt a), ite_eq_left a]
    rcases lt_trichotomy 0 y with b | b | b
    · have c := mul_neg_of_neg_of_pos a b
      rw [ite_eq_left b, ite_eq_right (not_lt_of_gt c), ite_eq_left c]
      decide
    · subst y; rw [mul_zero]
      simp only [lt_self_iff_false, ↓reduceIte]
      decide
    · rw [ite_eq_right (not_lt_of_gt b), ite_eq_left b, ite_eq_left (mul_pos_of_neg_of_neg a b)]
      decide

theorem conflict (x y t : K) (e : MulOK x y t)
    (a b c : Nat)
    (p : D x a) (q : D y b) (r : D t c)
    (g : (left.casesFor a &&& right.casesFor b &&& out.casesFor c) == 0) : False := by
  unfold MulOK at e
  subst t
  exact Row.done (sat x y) (Row.step (Row.step (left.obsBelow _ _ p)
    (right.obsBelow _ _ q)) (out.obsBelow _ _ r)) g

end Product

theorem orClash (x y : K) (j k : Kind)
    (h : Holds j x ∨ Holds k y)
    (a : D x (7 ^^^ maskOf j))
    (b : D y (7 ^^^ maskOf k)) : False := by
  rcases h with h|h
  · have g := intersect x _ _ ((holds_mask _ _).1 h) a
    cases j <;> exact botD _ g
  · have g := intersect y _ _ ((holds_mask _ _).1 h) b
    cases k <;> exact botD _ g
