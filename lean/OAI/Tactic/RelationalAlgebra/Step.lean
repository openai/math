module
public import OAI.Tactic.RelationalAlgebra.Op

/-!
# Proof step lemmas for the equational IR

Small lemmas to facilitate emitting proof terms. They cover the
symbolic inference rules, e.g. propagation on Boolean operations,
word splitting, and table domain bounds.
-/

@[expose] public section
namespace OAI.Tactic.RelationalAlgebra

open SIMD

namespace Step
open Op

local notation "tt₁" => Op.lit 1 1
local notation "ff₁" => Op.lit 1 0

theorem andIff : ∀ x y, Op.and 1 x y = tt₁ ↔ x = tt₁ ∧ y = tt₁ := by decide

theorem orIff : ∀ x y, Op.or 1 x y = tt₁ ↔ x = tt₁ ∨ y = tt₁ := by decide

theorem absurdEq (w) (x y : BitVec w) (h : ff₁ = tt₁) : x = y :=
  False.elim ((by decide : ff₁ ≠ tt₁) h)

theorem litFold (w) (x y : BitVec w) (h : decide (x = y) = true) :
    x = y :=
  of_decide_eq_true h

theorem litConflict (w) (x y : BitVec w) (h : decide (x ≠ y) = true) (e : x = y) :
    ff₁ = tt₁ :=
  False.elim ((of_decide_eq_true h) e)

theorem refute (x : BitVec 1) : (x = tt₁ → ff₁ = tt₁) → x = ff₁ := by
  revert x; decide

theorem widthZero (x : BitVec 0) : x = lit 0 0 := by
  revert x; decide

theorem ofBool (b : Bool) : BitVec.ofBool b = tt₁ ↔ b = true := by
  revert b; decide

theorem eq_iff {w} (x y : BitVec w) : Op.eq w x y = tt₁ ↔ x = y := by
  rw [Op.eq, ofBool, beq_iff_eq]

theorem eqIntro (w) (x y : BitVec w) : x = y → Op.eq w x y = tt₁ :=
  (eq_iff x y).mpr

theorem eqElim (w) (x y : BitVec w) : Op.eq w x y = tt₁ → x = y :=
  (eq_iff x y).mp

theorem mux0 (w) (c : BitVec 1) (x y : BitVec w) (h : c = ff₁) :
    mux w c x y = y := by subst c; rfl

theorem mux1 (w) (c : BitVec 1) (x y : BitVec w) (h : c = tt₁) :
    mux w c x y = x := by subst c; rfl

theorem andIntro : ∀ x y, x = tt₁ → y = tt₁ → Op.and 1 x y = tt₁ := by decide

theorem impElim :
    ∀ x y, Op.or 1 (Op.not 1 x) y = tt₁ → x = tt₁ → y = tt₁ := by decide

-- Unit clauses at one-bit gates.
theorem not0 : ∀ x, Op.not 1 x = ff₁ → x = tt₁ := by decide
theorem not1 : ∀ x, Op.not 1 x = tt₁ → x = ff₁ := by decide

theorem andLeft : ∀ x y, Op.and 1 x y = tt₁ → x = tt₁ := by decide
theorem andRight : ∀ x y, Op.and 1 x y = tt₁ → y = tt₁ := by decide
theorem andL0 : ∀ x y, x = ff₁ → Op.and 1 x y = x := by decide
theorem andL1 : ∀ x y, x = tt₁ → Op.and 1 x y = y := by decide
theorem andR0 : ∀ x y, y = ff₁ → Op.and 1 x y = y := by decide
theorem andR1 : ∀ x y, y = tt₁ → Op.and 1 x y = x := by decide

theorem orLeft : ∀ x y, Op.or 1 x y = ff₁ → x = ff₁ := by decide
theorem orRight : ∀ x y, Op.or 1 x y = ff₁ → y = ff₁ := by decide
theorem orL0 : ∀ x y, x = ff₁ → Op.or 1 x y = y := by decide
theorem orL1 : ∀ x y, x = tt₁ → Op.or 1 x y = x := by decide
theorem orR0 : ∀ x y, y = ff₁ → Op.or 1 x y = x := by decide
theorem orR1 : ∀ x y, y = tt₁ → Op.or 1 x y = y := by decide

theorem shlBig (w k) (x : BitVec w) (y : BitVec k)
    (h : decide (w ≤ y.toNat) = true) : shl w k x y = lit w 0 :=
  BitVec.shiftLeft_eq_zero (of_decide_eq_true h)

theorem lshrBig (w k) (x : BitVec w) (y : BitVec k)
    (h : decide (w ≤ y.toNat) = true) : lshr w k x y = lit w 0 :=
  BitVec.ushiftRight_eq_zero (of_decide_eq_true h)

/-! ## Bit slicing -/

theorem split (h l) (x : BitVec (h+l)) :
    x = app h l (extract (h+l) l h x) (extract (h+l) 0 l x) :=
  BitVec.extractLsb'_append_extractLsb'.symm

theorem split3 (h m l) (x : BitVec (h+(m+l))) :
    x = app h (m+l) (extract _ (l+m) h x)
      (app m l (extract _ l m x) (extract _ 0 l x)) := by
  unfold app extract
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (start₂ := l) (by omega),
    Nat.add_comm l m, BitVec.extractLsb'_append_extractLsb']

theorem projHigh (h l) (x : BitVec h) (y : BitVec l) :
    extract _ l h (app h l x y) = x :=
  BitVec.extractLsb'_append_eq_left

theorem projLow (h l) (x : BitVec h) (y : BitVec l) :
    extract _ 0 l (app h l x y) = y :=
  BitVec.extractLsb'_append_eq_right

private theorem cast_heq {w v} (h : w = v) (x : BitVec w) :
    BitVec.cast h x ≍ x := by subst v; rfl

-- For these two lemmas the emitter applies eq_of_heq;
-- both widths reduce to the same numeral.
theorem assoc (h m l) (x : BitVec h) (y : BitVec m) (z : BitVec l) :
    app (h+m) l (app h m x y) z ≍ app h (m+l) x (app m l y z) := by
  unfold app
  rw [BitVec.append_assoc]; exact cast_heq _ _

theorem emptyHigh (w) (x : BitVec w) :
    app 0 w (lit 0 0) x ≍ x := by
  unfold app
  rw [BitVec.append_of_zero_width _ _ rfl]; exact cast_heq _ _

theorem emptyLow (w) (x : BitVec w) :
    app w 0 x (lit 0 0) = x := BitVec.append_zero_width ..

theorem extractFull (w) (x : BitVec w) :
    extract w 0 w x = x := BitVec.extractLsb'_eq_self

theorem extractFar (w start len) (x : BitVec w)
    (h : decide (w ≤ start) = true) : extract w start len x = lit len 0 := by
  apply BitVec.eq_of_toNat_eq
  have h0 : x.toNat < 2^start :=
    Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (of_decide_eq_true h))
  simp [extract, lit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h0]

theorem extractPad (start k z) (x : BitVec (start+k)) :
    extract _ start (z+k) x = app z k (lit z 0) (extract _ start k x) := by
  rw [← extractFar (start+k) (start+k) z x (by simp)]
  exact (BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' rfl).symm

/-! ## Width and bounds helpers -/

theorem resize_toNat {w k} (x : BitVec w) (h : x.toNat < 2^k) :
    (extract w 0 k x).toNat = x.toNat := by
  simp [extract, Nat.mod_eq_of_lt h]

theorem lit_toNat {w n} (h : n < 2^w) : (lit w n).toNat = n := by
  simp [lit, Nat.mod_eq_of_lt h]

theorem ult_iff {w} (x y : BitVec w) :
    ult w x y = tt₁ ↔ x.toNat < y.toNat := by
  rw [ult, ofBool, BitVec.ult_eq_decide, decide_eq_true_eq]

theorem ultSelf (w) (x : BitVec w) : ult w x x = ff₁ :=
  refute _ (fun h => ((Nat.lt_irrefl _) ((ult_iff x x).mp h)).elim)

theorem below_iff {w n} (x : BitVec w) (h : n < 2^w) :
    ult w x (lit w n) = tt₁ ↔ x.toNat < n := by
  rw [ult_iff, lit_toNat h]

theorem lt_of_below {w n} (x : BitVec w) (h : ult w x (lit w n) = tt₁) :
    x.toNat < n :=
  Nat.lt_of_lt_of_le ((ult_iff ..).mp h) (Nat.mod_le ..)

theorem rebound {w k n} (x : BitVec w) (hn : n < 2^k) (h : x.toNat < n) :
    ult k (extract w 0 k x) (lit k n) = tt₁ ∧
    extract k 0 w (extract w 0 k x) = x := by
  have e := resize_toNat x (Nat.lt_trans h hn)
  constructor
  · rwa [below_iff _ hn, e]
  · apply BitVec.eq_of_toNat_eq
    rw [resize_toNat _ (by rw [e]; exact x.isLt), e]

theorem bound (w k n) (x : BitVec w) (hn : decide (n < 2^k) = true)
    (h : ult w x (lit w n) = tt₁) :
    ult k (extract w 0 k x) (lit k n) = tt₁ :=
  (rebound x (of_decide_eq_true hn) (lt_of_below _ h)).1

theorem boundBack (w k n) (x : BitVec w) (hn : decide (n < 2^k) = true)
    (h : ult w x (lit w n) = tt₁) :
    extract k 0 w (extract w 0 k x) = x :=
  (rebound x (of_decide_eq_true hn) (lt_of_below _ h)).2

theorem boundAny (w k n) (x : BitVec w) (hn : decide (n < 2^k) = true)
    (h : decide (2^w ≤ n) = true) :
    ult k (extract w 0 k x) (lit k n) = tt₁ :=
  (rebound x (of_decide_eq_true hn)
    (Nat.lt_of_lt_of_le x.isLt (of_decide_eq_true h))).1

theorem boundBackAny (w k n) (x : BitVec w) (hn : decide (n < 2^k) = true)
    (h : decide (2^w ≤ n) = true) :
    extract k 0 w (extract w 0 k x) = x :=
  (rebound x (of_decide_eq_true hn)
    (Nat.lt_of_lt_of_le x.isLt (of_decide_eq_true h))).2

end Step
end OAI.Tactic.RelationalAlgebra
