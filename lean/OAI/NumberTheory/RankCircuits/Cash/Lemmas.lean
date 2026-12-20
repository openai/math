module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Small proof steps used in polynomial certificates. -/

namespace OAI.NumberTheory.RankCircuits.Cash.Proof

@[expose] public section

universe u

class Setup (K : Type u) where
  f : Field K
  o : LinearOrder K
  h : letI := f; letI := o; IsStrictOrderedRing K

attribute [implicit_reducible] Setup.f Setup.o
attribute [local instance] Setup.f Setup.o
local instance {K : Type u} [Setup K] : IsStrictOrderedRing K := Setup.h

structure Q where
  p : Nat
  n : Nat
  d : Nat

variable {K : Type u} [Setup K]

noncomputable section

def val (a : Q) : K := (a.p - (a.n : K)) / (a.d + 1 : K)

-- Fast syntactic arithmetic via cross-multiplication
def okAdd (a b c : Q) : Bool :=
  let r := Nat.add a.d 1
  let s := Nat.add b.d 1
  let t := Nat.add c.d 1
  let left := (a.p*s+b.p*r)*t + c.n*(r*s)
  let right := (a.n*s+b.n*r)*t + c.p*(r*s)
  left == right

def okMul (a b c : Q) : Bool :=
  let u := (a.d+1)*(b.d+1)
  let t := Nat.add c.d 1
  let left := (a.p*b.p+a.n*b.n)*t + c.n*u
  let right := (a.p*b.n+a.n*b.p)*t + c.p*u
  left == right

theorem add_ok (a b c : Q) (h : okAdd a b c = true) :
    val a + val b = (val c : K) := by
  unfold okAdd at h
  have h := congrArg (fun z : Nat => (z : K)) (eq_of_beq h)
  push_cast at h
  unfold val
  field_simp
  linear_combination h

theorem mul_ok (a b c : Q) (h : okMul a b c = true) :
    val a * val b = (val c : K) := by
  unfold okMul at h
  have h := congrArg (fun z : Nat => (z : K)) (eq_of_beq h)
  push_cast at h
  unfold val
  field_simp
  linear_combination h

theorem pos_ok (a : Q) (h : Nat.ble (Nat.add a.n 1) a.p = true) :
    0 < (val a : K) := div_pos
  (sub_pos.mpr (Nat.cast_lt.mpr (Nat.le_of_ble_eq_true h))) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg a.d) one_pos)

-- Normal form expressions
def z : K := 0
def node (a b : K) : K := a+b
def leaf (c : Q) (m : K) : K := val c * m
def eps : K := 1
def pre (x : K) (n : Nat) (m : K) : K := x ^ n * m

def AddOK (a b c : K) := a+b=c
def MulOK (a b c : K) := a*b=c

-- Addition
theorem azl (x : K) : AddOK z x x := zero_add _
theorem azr (x : K) : AddOK x z x := add_zero _
theorem aj (x y : K) : AddOK x y (node x y) := rfl
theorem ajs (x y : K) : AddOK x y (node y x) := add_comm _ _

theorem both (x y u v s t r : K)
    (a : AddOK x u s) (b : AddOK y v t) (c : AddOK s t r) :
    AddOK (node x y) (node u v) r := by
  unfold AddOK at *
  unfold node
  subst s; subst t; subst r; exact add_add_add_comm ..

theorem left0 (x y u t r : K)
    (a : AddOK x u t) (b : AddOK t y r) :
    AddOK (node x y) u r := by
  unfold AddOK at *
  unfold node
  subst t; subst r; ac_rfl

theorem left1 (x y u t r : K)
    (a : AddOK y u t) (b : AddOK x t r) :
    AddOK (node x y) u r := by
  unfold AddOK at *
  unfold node
  subst t; subst r; ac_rfl

theorem right0 (x y u t r : K)
    (a : AddOK u x t) (b : AddOK t y r) :
    AddOK u (node x y) r := by
  unfold AddOK at *
  unfold node
  subst t; subst r; ac_rfl

theorem right1 (x y u t r : K)
    (a : AddOK u y t) (b : AddOK x t r) :
    AddOK u (node x y) r := by
  unfold AddOK at *
  unfold node
  subst t; subst r; ac_rfl

theorem aLeaf (m : K) (a b c : Q) (h : okAdd a b c = true) :
    AddOK (leaf a m) (leaf b m) (leaf c m) := by
  unfold AddOK leaf; rw [← add_mul, add_ok _ _ _ h]

theorem cLeaf (m : K) (a b : Q) (h : okAdd a b ⟨0, 0, 0⟩ = true) :
    AddOK (leaf a m) (leaf b m) z := by
  unfold AddOK leaf z
  rw [← add_mul, add_ok _ _ _ h]
  simp [val]

-- Multiplication
theorem mzl (x : K) : MulOK z x z := zero_mul _
theorem mzr (x : K) : MulOK x z z := mul_zero _

theorem mulL (x y u s t r : K)
    (a : MulOK x u s) (b : MulOK y u t) (c : AddOK s t r) :
    MulOK (node x y) u r := by
  unfold MulOK at *
  unfold node
  rw [add_mul, a, b]; exact c

theorem mulR (x y u s t r : K)
    (a : MulOK u x s) (b : MulOK u y t) (c : AddOK s t r) :
    MulOK u (node x y) r := by
  unfold MulOK at *
  unfold node
  rw [mul_add, a, b]; exact c

theorem mLeaf (m n r : K) (a b c : Q)
    (h : MulOK m n r) (p : okMul a b c = true) :
    MulOK (leaf a m) (leaf b n) (leaf c r) := by
  unfold MulOK leaf
  unfold MulOK at h
  rw [mul_mul_mul_comm, h, mul_ok _ _ _ p]

theorem epsL (x : K) : MulOK eps x x := one_mul _
theorem epsR (x : K) : MulOK x eps x := mul_one _

theorem preL (x u v r : K) (n : Nat) (h : MulOK u v r) :
    MulOK (pre x n u) v (pre x n r) := by
  unfold MulOK at *
  unfold pre; rw [mul_assoc, h]

theorem preR (x u v r : K) (n : Nat) (h : MulOK u v r) :
    MulOK u (pre x n v) (pre x n r) := by
  unfold MulOK at *
  unfold pre; rw [mul_left_comm, h]

theorem preB (x u v r : K) (m n : Nat) (h : MulOK u v r) :
    MulOK (pre x m u) (pre x n v) (pre x (Nat.add m n) r) := by
  unfold MulOK at *
  unfold pre
  rw [mul_mul_mul_comm, h, ← pow_add]
  rfl

-- Sign calculus
inductive Kind
  | eq | ge | gt
  deriving BEq, Inhabited, Repr

def Kind.add : Kind → Kind → Kind
  | .eq, b => b
  | a, .eq => a
  | .ge, .ge => .ge
  | _, _ => .gt

def Kind.mul : Kind → Kind → Kind
  | .eq, _ | _, .eq => .eq
  | .gt, .gt => .gt
  | _, _ => .ge

def Holds (k : Kind) (x : K) : Prop :=
  match k with
  | .eq => x = 0
  | .ge => 0 ≤ x
  | .gt => 0 < x

theorem hadd (a b : Kind) (x y r : K) (h : Holds a x) (j : Holds b y)
    (p : AddOK x y r) : Holds (a.add b) r := by
  unfold AddOK at p
  subst r
  cases a <;> cases b <;> dsimp [Holds, Kind.add] at *
  all_goals first | simpa [h] using j | simpa [j] using h |
    exact add_nonneg h j | exact add_pos_of_nonneg_of_pos h j |
    exact add_pos_of_pos_of_nonneg h j | exact add_pos h j

theorem hge (a : Kind) (x : K) (h : Holds a x) : Holds .ge x := by
  cases a <;> dsimp [Holds] at *
  · exact h.ge
  · exact h
  · exact h.le

theorem hmul (a b : Kind) (x y r : K) (h : Holds a x) (j : Holds b y)
    (p : MulOK x y r) : Holds (a.mul b) r := by
  have hx : 0 ≤ x := hge a x h
  have hy : 0 ≤ y := hge b y j
  unfold MulOK at p
  subst r
  cases a <;> cases b <;> dsimp [Holds, Kind.mul] at *
    <;> first | exact mul_nonneg hx hy | exact mul_pos h j |
        exact mul_eq_zero_of_left h _ | exact mul_eq_zero_of_right _ j

theorem heqMul (x y r : K) (h : Holds .eq x) (p : MulOK x y r) :
    Holds .eq r := by
  change x = 0 at h
  exact Eq.trans (Eq.symm p) (mul_eq_zero_of_left h _)

theorem hsq (x r : K) (p : MulOK x x r) : Holds .ge r := by
  unfold MulOK at p
  subst r; exact mul_self_nonneg _

theorem hpos (a : Q) (h : Nat.ble (Nat.add a.n 1) a.p = true) :
    Holds .gt (leaf a eps : K) :=
  mul_pos (pos_ok a h) one_pos

theorem hz : Holds .eq (z : K) := rfl

theorem hfalse (h : Holds .gt (z : K)) : False := lt_irrefl (0 : K) h

theorem heq (x y : K) (h : Holds .ge x) (j : Holds .ge y)
    (p : AddOK x y z) : Holds .eq x := by
  change 0 ≤ x at h
  exact le_antisymm ((le_add_of_nonneg_right j).trans (le_of_eq p)) h

theorem branchWeak (x y : K) (h : AddOK x y z) :
    Holds .ge x ∨ Holds .gt y := by
  have e : -x=y := neg_eq_of_add_eq_zero_right h
  subst y
  exact (le_or_gt 0 x).imp_right neg_pos.mpr

theorem branchStrong (x y : K) (h : AddOK x y z) :
    Holds .gt x ∨ Holds .ge y := by
  have e : -x=y := neg_eq_of_add_eq_zero_right h
  subst y
  exact (lt_or_ge 0 x).imp_right neg_nonneg.mpr

end
