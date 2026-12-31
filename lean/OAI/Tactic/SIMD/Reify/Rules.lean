module

public import OAI.Tactic.BitVec
public import OAI.Tactic.SIMD.Basic
public import OAI.Tactic.SIMD.Term

/-!
Reification lemmas. The reifier reads the term directly out of each instantiated
lemma statement. After semantics and operation parameters, arguments are:
child terms, child scalar expressions, child proofs, (optional extra args).
-/

public section
namespace OAI.Tactic.SIMD.Reify.Rule

variable (Var Lut : Nat → Type) (vars : ∀ {w}, Var w → BitVec w)
    (luts : ∀ {w}, Lut w → Nat → BitVec w)
local notation "T" => Tm Var Lut
local notation "E" => Tm.eval vars luts

private theorem cases1 (x : BitVec 1) : x = 0 ∨ x = 1 := by
  have := x.isLt
  rw [←BitVec.toNat_inj, ←BitVec.toNat_inj]
  change x.toNat = 0 ∨ x.toNat = 1
  omega

theorem literal (w n) : E (.lit w n) = BitVec.ofNat w n := rfl

theorem truth : (E (.lit 1 1) = 1 ↔ True) := iff_of_true rfl trivial
theorem falsity : (E (.lit 1 0) = 1 ↔ False) :=
  iff_of_false (show (0 : BitVec 1) ≠ 1 by decide) not_false

theorem lookup (w k) (l : Lut w)
    (x : T k) (n) (hx : (E x).toNat = n) :
    E (.lookup l x) = luts l n := by subst n; rfl

/-! ## Words -/

section
variable (w : Nat) (x y : Tm Var Lut w) (a b : BitVec w) (hx : Tm.eval vars luts x = a) (hy : Tm.eval vars luts y = b)
include hx

theorem bnot : E (.not x) = ~~~a := by subst a; rfl
theorem neg : E (.sub (.lit w 0) x) = -a := by
  rw [Tm.eval, hx, Tm.eval]; simp

theorem toNat : (E x).toNat = a.toNat := by rw [hx]

include hy
theorem band : E (.and x y) = a &&& b := by rw [Tm.eval, hx, hy]
theorem bor : E (.or x y) = a ||| b := by rw [Tm.eval, hx, hy]
theorem bxor : E (.xor x y) = a ^^^ b := by rw [Tm.eval, hx, hy]
theorem badd : E (.add x y) = a + b := by rw [Tm.eval, hx, hy]
theorem bsub : E (.sub x y) = a - b := by rw [Tm.eval, hx, hy]
theorem bmul : E (.mul x y) = a * b := by rw [Tm.eval, hx, hy]
theorem budiv : E (.udiv x y) = a / b := by rw [Tm.eval, hx, hy]
theorem bumod : E (.umod x y) = a % b := by rw [Tm.eval, hx, hy]

theorem bult : E (.ult x y) = BitVec.ofBool (a.ult b) := by rw [Tm.eval, hx, hy]
theorem blt : (E (.ult x y) = 1 ↔ a < b) := by
  rw [Tm.eval, hx, hy, BitVec.ofBool_eq_one]
  exact BitVec.ult_iff_lt
theorem ble : (E (.not (.ult y x)) = 1 ↔ a ≤ b) := by
  rw [Tm.eval, Tm.eval, hx, hy]
  rw [← BitVec.not_lt, ← BitVec.ult_iff_lt]
  cases b.ult a <;> decide

end

theorem extract (w s l) (x : T w) (a) (hx : E x = a) :
    E (.extract s l x) = a.extractLsb' s l := by rw [Tm.eval, hx]

theorem resize (w k) (x : T w) (a) (hx : E x = a) :
    E (.extract 0 k x) = a.setWidth k := by
  rw [Tm.eval, hx, ←BitVec.toNat_inj]; simp

theorem append (w k) (x : T w) (y : T k) (a b)
    (hx : E x = a) (hy : E y = b) :
    E (.app x y) = a ++ b := by rw [Tm.eval, hx, hy]

section
variable (w k : Nat) (x : Tm Var Lut w) (y : Tm Var Lut k) (a : BitVec w) (n : Nat)
    (hx : Tm.eval vars luts x = a) (hy : (Tm.eval vars luts y).toNat = n)
include hx hy

theorem shl : E (.shl x y) = a <<< n := by rw [Tm.eval, hx, hy]
theorem lshr : E (.lshr x y) = a >>> n := by rw [Tm.eval, hx, hy]

theorem getBit : E (.extract 0 1 (.lshr x y)) = BitVec.ofBool (a.getLsbD n) := by
  rw [Tm.eval, Tm.eval, hx, hy]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have : i = 0 := by omega
  subst i
  simp

theorem getElemBit (h : n < w) :
    E (.extract 0 1 (.lshr x y)) = BitVec.ofBool a[n] := by
  rw [getBit Var Lut vars luts w k x y a n hx hy, BitVec.getLsbD_eq_getElem h]

end

/-! ## Logic -/

section
variable (x y : Tm Var Lut 1) (a b : Bool)
    (hx : Tm.eval vars luts x = BitVec.ofBool a) (hy : Tm.eval vars luts y = BitVec.ofBool b)
include hx

theorem boolNot : E (.not x) = BitVec.ofBool (!a) := by
  rw [Tm.eval, hx]
  cases a <;> rfl

include hy

theorem boolAnd : E (.and x y) = BitVec.ofBool (a && b) := by
  rw [Tm.eval, hx, hy]
  cases a <;> cases b <;> rfl

theorem boolOr : E (.or x y) = BitVec.ofBool (a || b) := by
  rw [Tm.eval, hx, hy]
  cases a <;> cases b <;> rfl

theorem boolXor : E (.xor x y) = BitVec.ofBool (xor a b) := by
  rw [Tm.eval, hx, hy]
  cases a <;> cases b <;> rfl

end

section
variable (x y : Tm Var Lut 1) (a b : Prop)
    (hx : Tm.eval vars luts x = 1 ↔ a) (hy : Tm.eval vars luts y = 1 ↔ b)
include hx

theorem pnot : (E (.not x) = 1 ↔ ¬a) := by
  rw [Tm.eval, ←hx]
  rcases cases1 (E x) with h|h <;> rw [h] <;> decide

theorem decideBool (d : Decidable a) : E x = BitVec.ofBool (@decide a d) := by
  rcases cases1 (E x) with h|h
  · have ha : ¬a := mt hx.mpr (by rw [h]; decide)
    simp [ha, h]
  · simp [hx.mp h, h]

include hy

theorem pand : (E (.and x y) = 1 ↔ (a ∧ b)) := by
  rw [Tm.eval, ←hx, ←hy]
  rcases cases1 (E x) with h|h <;> rcases cases1 (E y) with g|g <;>
    rw [h, g] <;> decide

theorem por : (E (.or x y) = 1 ↔ (a ∨ b)) := by
  rw [Tm.eval, ←hx, ←hy]
  rcases cases1 (E x) with h|h <;> rcases cases1 (E y) with g|g <;>
    rw [h, g] <;> decide

theorem pimp : (E (.or (.not x) y) = 1 ↔ (a → b)) := by
  rw [Tm.eval, Tm.eval, ←hx, ←hy]
  rcases cases1 (E x) with h|h <;> rcases cases1 (E y) with g|g <;>
    rw [h, g] <;> decide

theorem piff : (E (.eq x y) = 1 ↔ (a ↔ b)) := by
  rw [Tm.eval, ←hx, ←hy]
  rcases cases1 (E x) with h|h <;> rcases cases1 (E y) with g|g <;>
    rw [h, g] <;> decide

theorem peq : (E (.eq x y) = 1 ↔ (a = b)) := by
  rw [Tm.eval, eq_iff_iff, ←hx, ←hy]
  rcases cases1 (E x) with h|h <;> rcases cases1 (E y) with g|g <;>
    rw [h, g] <;> decide

end

private theorem emux {w} (c : T 1) (x y : T w) :
    E (.mux c x y) = if E c = 1 then E x else E y := by
  rw [Tm.eval]
  rcases cases1 (E c) with h|h <;> rw [h] <;> rfl

theorem pite (c x y : T 1) (p a b : Prop)
    (hc : E c = 1 ↔ p) (hx : E x = 1 ↔ a) (hy : E y = 1 ↔ b)
    (d : Decidable p) :
    (E (.mux c x y) = 1 ↔ @ite Prop p d a b) := by
  rw [emux]
  split <;> simp_all

/-- Use an equality proposition as Boolean equality. -/
theorem toBEq (α : Type) [be : BEq α] [LawfulBEq α]
    (x : T 1) (a b : α) (hx : E x = 1 ↔ a = b) :
    E x = BitVec.ofBool (a == b) := by
  rcases cases1 (E x) with h|h
  · have ne : a ≠ b := mt hx.mpr (by rw [h]; decide)
    have : (a == b) = false := by simpa using ne
    rw [h, this]; rfl
  · simp [h, hx.mp h]

/-! ## Records -/

theorem dataEq (α : Type) [Codec α] (x y : T (Codec.width α)) (a b : α)
    (hx : E x = Codec.encode a) (hy : E y = Codec.encode b) :
    (E (.eq x y) = 1 ↔ a = b) := by
  rw [Tm.eval, hx, hy, BitVec.ofBool_eq_one, beq_iff_eq]
  exact Codec.encode_injective.eq_iff

theorem dataIte (α : Type) [Codec α] (c : T 1)
    (x y : T (Codec.width α)) (p : Prop) (a b : α)
    (hc : E c = 1 ↔ p) (hx : E x = Codec.encode a) (hy : E y = Codec.encode b)
    (d : Decidable p) :
    E (.mux c x y) = Codec.encode (@ite α p d a b) := by
  rw [emux]
  split <;> simp_all

theorem decode (α : Type) [Codec α] (x : T (Codec.width α))
    (a) (hx : E x = a) :
    E x = Codec.encode (Codec.decode a : α) := by simpa

theorem projLow (w k) (x : T (w + k)) (hi : BitVec w) (lo : BitVec k)
    (hx : E x = hi ++ lo) :
    E (.extract 0 k x) = lo := by
  rw [Tm.eval, hx, BitVec.extractLsb'_append_eq_right]

theorem projHigh (w k) (x : T (w + k)) (hi : BitVec w) (lo : BitVec k)
    (hx : E x = hi ++ lo) :
    E (.extract k w x) = hi := by
  rw [Tm.eval, hx, BitVec.extractLsb'_append_eq_left]

/-! ## Bounded naturals -/

theorem natLiteral (w n) (h : n.blt (1 <<< w) = true) :
    (E (.lit w n)).toNat = n := by
  rw [Tm.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  simpa [Nat.shiftLeft_eq] using h

theorem ofNat (w k) (x : T w) (n) (hx : (E x).toNat = n) :
    E (.extract 0 k x) = BitVec.ofNat k n := by
  rw [Tm.eval, ←hx, ←BitVec.toNat_inj]; simp

private theorem extNat (w k) (x : T w) (h : w ≤ k) :
    (E (.extract 0 k x)).toNat = (E x).toNat := by
  rw [ofNat Var Lut vars luts w k x _ rfl, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (E x).isLt (Nat.pow_le_pow_right (by decide) h))

theorem natWiden (w k) (x : T w) (n) (hx : (E x).toNat = n)
    (h : w.ble k = true) :
    (E (.extract 0 k x)).toNat = n :=
  (extNat Var Lut vars luts w k x (by simpa using h)).trans hx

theorem natAdd (w) (x y : T w) (a b)
    (hx : (E x).toNat = a) (hy : (E y).toNat = b) :
    (E (.add (.extract 0 (w+1) x) (.extract 0 (w+1) y))).toNat = a + b := by
  subst a; subst b
  rw [Tm.eval, BitVec.toNat_add, extNat, extNat]
  · apply Nat.mod_eq_of_lt
    have := (E x).isLt
    have := (E y).isLt
    rw [Nat.pow_succ]
    omega
  · omega
  · omega

theorem natMul (w k) (x : T w) (y : T k) (a b)
    (hx : (E x).toNat = a) (hy : (E y).toNat = b) :
    (E (.mul (.extract 0 (w+k) x) (.extract 0 (w+k) y))).toNat = a*b := by
  subst a; subst b
  rw [Tm.eval, BitVec.toNat_mul, extNat, extNat]
  · apply Nat.mod_eq_of_lt
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (E x).isLt (E y).isLt
  · omega
  · omega

section
variable (w : Nat) (x y : Tm Var Lut w) (a b : Nat)
    (hx : (Tm.eval vars luts x).toNat = a) (hy : (Tm.eval vars luts y).toNat = b)
include hx hy

theorem natEq : (E (.eq x y) = 1 ↔ a = b) := by
  rw [Tm.eval, BitVec.ofBool_eq_one, beq_iff_eq, ←BitVec.toNat_inj, hx, hy]

theorem natLt : (E (.ult x y) = 1 ↔ a < b) := by
  rw [Tm.eval, BitVec.ofBool_eq_one, BitVec.ult_iff_toNat_lt, hx, hy]

theorem natLe : (E (.not (.ult y x)) = 1 ↔ a ≤ b) := by
  rw [ble Var Lut vars luts w x y _ _ rfl rfl, BitVec.le_def, hx, hy]

theorem natSub :
    (E (.mux (.ult x y) (.lit w 0) (.sub x y))).toNat = a - b := by
  subst a; subst b
  rw [emux, Tm.eval, Tm.eval, Tm.eval]
  split
  next h =>
    rw [BitVec.ofBool_eq_one, BitVec.ult_iff_toNat_lt] at h
    simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
  next h =>
    rw [BitVec.ofBool_eq_one, BitVec.ult_iff_lt] at h
    exact BitVec.toNat_sub_of_le (BitVec.not_lt.mp h)

theorem natDiv : (E (.udiv x y)).toNat = a / b := by
  rw [Tm.eval, BitVec.toNat_udiv, hx, hy]

theorem natMod : (E (.umod x y)).toNat = a % b := by
  rw [Tm.eval, BitVec.toNat_umod, hx, hy]

theorem natAnd : (E (.and x y)).toNat = a &&& b := by
  rw [Tm.eval, BitVec.toNat_and, hx, hy]

theorem natOr : (E (.or x y)).toNat = a ||| b := by
  rw [Tm.eval, BitVec.toNat_or, hx, hy]

theorem natXor : (E (.xor x y)).toNat = a ^^^ b := by
  rw [Tm.eval, BitVec.toNat_xor, hx, hy]

end

theorem natShr (w k) (x : T w) (y : T k) (a b)
    (hx : (E x).toNat = a) (hy : (E y).toNat = b) :
    (E (.lshr x y)).toNat = a >>> b := by
  rw [Tm.eval, BitVec.toNat_ushiftRight, hx, hy]

theorem natTest (w k) (x : T w) (y : T k) (a b)
    (hx : (E x).toNat = a) (hy : (E y).toNat = b) :
    E (.extract 0 1 (.lshr x y)) = BitVec.ofBool (a.testBit b) := by
  subst a
  rw [getBit Var Lut vars luts w k x y _ b rfl hy]; rfl

theorem natShl (w k) (x : T w) (a) (hx : (E x).toNat = a) :
    (E (.app x (.lit k 0))).toNat = a <<< k := by
  rw [Tm.eval, Tm.eval, BitVec.toNat_append, hx]; simp

theorem natIte (w) (c : T 1) (x y : T w) (p : Prop) (a b)
    (hc : E c = 1 ↔ p) (hx : (E x).toNat = a) (hy : (E y).toNat = b)
    (d : Decidable p) :
    (E (.mux c x y)).toNat = @ite Nat p d a b := by
  rw [emux]
  split <;> simp_all

theorem ofNatLT (w k) (x : T w) (n) (hx : (E x).toNat = n) (h : n < 2 ^ k) :
    E (.extract 0 k x) = BitVec.ofNatLT n h := by
  rw [ofNat Var Lut vars luts w k x n hx, BitVec.ofNatLT_eq_ofNat]

theorem dynExtract (w k l) (x : T w) (s : T k) (a n)
    (hx : E x = a) (hs : (E s).toNat = n) :
    E (.extract 0 l (.lshr x s)) = a.extractLsb' n l := by
  rw [Tm.eval, Tm.eval, hx, hs, ←BitVec.toNat_inj]; simp

theorem dataCond (α : Type) [Codec α] (c : T 1)
    (x y : T (Codec.width α)) (p : Bool) (a b : α)
    (hc : E c = BitVec.ofBool p) (hx : E x = Codec.encode a) (hy : E y = Codec.encode b) :
    E (.mux c x y) = Codec.encode (cond p a b) := by
  rw [Tm.eval, hc, hx, hy]
  cases p <;> rfl

theorem natCond (w) (c : T 1) (x y : T w) (p : Bool) (a b)
    (hc : E c = BitVec.ofBool p) (hx : (E x).toNat = a) (hy : (E y).toNat = b) :
    (E (.mux c x y)).toNat = cond p a b := by
  rw [Tm.eval, hc, ←hx, ←hy]
  cases p <;> rfl

theorem pcond (c x y : T 1) (p : Bool) (a b : Prop)
    (hc : E c = BitVec.ofBool p) (hx : E x = 1 ↔ a) (hy : E y = 1 ↔ b) :
    (E (.mux c x y) = 1 ↔ cond p a b) := by
  rw [Tm.eval, hc, ←hx, ←hy]
  cases p <;> rfl

end OAI.Tactic.SIMD.Reify.Rule
