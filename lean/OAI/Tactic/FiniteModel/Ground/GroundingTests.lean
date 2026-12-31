module

public import OAI.Tactic.BitVec
public import OAI.Tactic.SIMD.Column

/-! Boolean column tests. -/

@[expose] public section
attribute [simp] BitVec.ofBool_eq_one

namespace OAI.Tactic.FiniteModel.Ground.Tests
open SIMD

def yes : Col 1 := Col.lit 1 1
def no : Col 1 := Col.lit 1 0
def both := Col.and 1
def imp (p q : Col 1) := Col.mux 1 p q yes
def eq {w} := Col.eq w
def lt {w} := Col.ult w
def le {w} (x y : Col w) := Col.not 1 (lt y x)
def bool (b : Bool) := Col.lit 1 b.toNat

@[simp] theorem yes_ok (i : Nat) : yes i = 1 := rfl

@[simp] theorem no_ok (i : Nat) : ¬ no i = 1 := by
  change ¬ (0:BitVec 1) = 1
  decide

private theorem both_bit (x y : BitVec 1) : x &&& y = 1 ↔ x = 1 ∧ y = 1 := by
  revert x y; decide

@[simp] theorem both_ok (p q : Col 1) (i : Nat) : both p q i = 1 ↔ p i = 1 ∧ q i = 1 :=
  both_bit ..

private theorem imp_bit (x y : BitVec 1) :
    cond x[0] y (1 : BitVec 1) = 1 ↔ (x = 1 → y = 1) := by
  revert x y; decide

@[simp] theorem imp_ok (p q : Col 1) (i : Nat) : imp p q i = 1 ↔ (p i = 1 → q i = 1) :=
  imp_bit ..

@[simp] theorem eq_ok {w} (x y : Col w) (i : Nat) : eq x y i = 1 ↔ x i = y i := by
  rw [eq, Col.eq, BitVec.ofBool_eq_one, beq_iff_eq]

@[simp] theorem lt_ok {w} (x y : Col w) (i : Nat) : lt x y i = 1 ↔ x i < y i := by
  rw [lt, Col.ult, BitVec.ofBool_eq_one, BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.lt_def]

private theorem not_bit (x : BitVec 1) : ~~~x = 1 ↔ ¬ x = 1 := by revert x; decide

@[simp] theorem not_ok (x : Col 1) (i : Nat) : Col.not 1 x i = 1 ↔ ¬ x i = 1 :=
  not_bit ..

@[simp] theorem le_ok {w} (x y : Col w) (i : Nat) : le x y i = 1 ↔ x i ≤ y i := by
  rw [le, not_ok, lt_ok, BitVec.not_lt]

theorem bool_bit (b : Bool) (i : Nat) : bool b i = BitVec.ofBool b := by cases b <;> rfl

def fits (n : Nat) : Bool := n < 2^32
def lit (n : Nat) := Col.lit 32 n

theorem fits_lt {n} (hn : fits n = true) : n < 2^32 := of_decide_eq_true hn

theorem lt_lit {n} (hn : fits n = true) (i : Nat) (a : BitVec 32) :
    a < lit n i ↔ a.toNat < n := by
  rw [BitVec.lt_def, lit, Col.lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (fits_lt hn)]

end OAI.Tactic.FiniteModel.Ground.Tests
