module
public import OAI.Tactic.RelationalAlgebra.Step.Mask

/-!
# Bit tile rotation

To transpose a series of square tiles of bits (up to reversing one
axis), do a row rotation, a vertical barrel shift and a final splice.
Allow one extra tile height at the end. Vertical shift can cross
tiles so gathers are just translations.

Let a tile have height and width W = 2^b. Consider a bit at (r,c)
within its tile. First rotate row r by r to the right (towards LSB,
column 0): now at column d=c−r mod W. Shift column d down by d:
now at global row *tile base +* c, possibly plus W. Finally align
to column W−1−r mod W. The new row c combines contributions from
rows c (left shifted W−1−c) and c+W (right shifted c+1).
-/

@[expose] public section
namespace OAI.Tactic.RelationalAlgebra.Step
open SIMD Op
local notation "yes" => lit 1 1
local notation "bit(" x "," i ")" => extract _ 0 1 (lshr _ _ x i)
local notation "plusOne(" b "," x ")" => add (b+1) (extract b 0 (b+1) x) (lit _ 1)

private theorem inc (b) (x : BitVec b) : plusOne(b,x).toNat = x.toNat+1 := by
  have h := x.isLt
  have hs : x.toNat+1 < 2^(b+1) := by rw [Nat.pow_succ]; omega
  rw [add, BitVec.toNat_add, lit_toNat (by omega), resize_toNat x (by omega), Nat.mod_eq_of_lt hs]

private theorem splitDiff (b) (r c : BitVec b) :
    r.toNat + (sub b c r).toNat = c.toNat ∨
    r.toNat + (sub b c r).toNat = c.toNat + 2^b := by
  have hr := r.isLt
  have hc := c.isLt
  unfold sub
  by_cases h : r ≤ c
  · have := BitVec.le_def.mp h
    rw [BitVec.toNat_sub_of_le h]
    omega
  · rw [BitVec.le_def] at h
    rw [BitVec.toNat_sub', Nat.mod_eq_of_lt (by omega)]
    omega

theorem tilePre (b) (x : BitVec (2^b)) (r c : BitVec b) :
    bit(Op.or _ (lshr _ _ x r) (shl _ _ x plusOne(b, Op.not _ r)), sub b c r) =
    bit(x,c) := by
  have hr := r.isLt
  have hc := c.isLt
  rw [readBit, Op.or, lshr, shl, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft, decide_eq_true (sub b c r).isLt, inc,
    Op.not, BitVec.toNat_not, readBit]
  rcases splitDiff b r c with h|h
  · rw [h, decide_eq_true (by omega)]; simp
  · rw [BitVec.getLsbD_of_ge _ _ (by omega), decide_eq_false (by omega),
      show (sub b c r).toNat - (2^b - 1 - r.toNat + 1) = c.toNat from by omega]
    simp

local notation "off(" k "," s "," d ")" => extract s 0 k (extract _ 0 s d)
local notation "whereAt(" k "," s "," x "," d ")" => add k x off(k,s,d)

theorem tileZero (k b) (x : BitVec k) (d : BitVec b) :
    whereAt(k,0,x,d) = x := by
  simp [add, extract]

section
variable (n k b s : Nat) (t : Col (2^b)) (stripe : BitVec (2^b))
variable (x : BitVec k) (d : BitVec b)

local notation "dest" => whereAt(k,s+1,x,d)
local notation "orig" => whereAt(k,s,x,d)
local notation "val" => row (2^b) k n t
local notation "delta" => lit k (2^s)

theorem tileStep (ok : decide (∀ j : BitVec b,
      off(k,s+1,j) = if stripe.getLsbD j.toNat then off(k,s,j) + delta else off(k,s,j)) = true) :
    bit(Op.or _ (Op.and _ stripe (val (sub k dest delta)))
      (Op.and _ (Op.not _ stripe) (val dest)), d) =
    bit(val orig,d) := by
  rw [readBit, Op.or, Op.and, Op.and, Op.not, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true d.isLt, readBit,
    (of_decide_eq_true ok d)]
  cases h : stripe.getLsbD d.toNat
  · simp
  · simp [add, sub, ← BitVec.add_assoc, BitVec.add_sub_cancel]

end

private theorem code (a b) (g : BitVec a) (r : BitVec b) :
    (app _ _ g r).toNat = g.toNat * 2^b + r.toNat := by
  rw [app, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt r.isLt, Nat.shiftLeft_eq]

theorem tileBound (n a b m s) (g : BitVec a) (r d : BitVec b)
    (size : decide ((m+1)*2^b ≤ n ∧ n < 2^(a+b)) = true)
    (hg : ult a g (lit a m) = yes) :
    ult _ whereAt(a+b,s,app a b g r,d) (lit _ n) = yes := by
  have small : off(a+b,s,d).toNat < 2^b := by
    simp [extract]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.lt_of_le_of_lt (Nat.mod_le ..) d.isLt)
  obtain ⟨hn,bnd⟩ := of_decide_eq_true size
  rw [below_iff _ bnd, add, BitVec.toNat_add, code]
  have h := Nat.mul_le_mul_right (2^b) (lt_of_below g hg)
  rw [Nat.succ_mul] at h hn
  exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega)

variable (n a b : Nat) (t : Col (2^b)) (g : BitVec a) (r c : BitVec b)
local notation "src" => app a b g r
local notation "dst" => app a b g c
local notation "diff" => sub b c r
local notation "val" => row (2^b) (a+b) n t
local notation "high" => add (a+b) dst (lit _ (2^b))

theorem tilePost :
    bit(Op.or _ (shl _ _ (val dst) (Op.not b c))
      (lshr _ _ (val high) plusOne(b,c)), Op.not b r) =
    bit(val whereAt(a+b,b,src,diff), diff) := by
  rw [readBit, Op.or, shl, lshr, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, decide_eq_true (Op.not b r).isLt, inc, Op.not, Op.not,
    BitVec.toNat_not, BitVec.toNat_not, readBit]
  have os : off(a+b,b,diff).toNat = (diff).toNat := by
    rw [extractFull, resize_toNat]
    exact Nat.lt_of_lt_of_le (diff).isLt (Nat.pow_le_pow_right (by decide) (by omega))
  have hr := r.isLt
  have hc := c.isLt
  have hd := (diff).isLt
  rcases splitDiff b r c with h|h
  · have e : whereAt(a+b,b,src,diff) = dst := by
      apply BitVec.eq_of_toNat_eq
      rw [add, BitVec.toNat_add, code, os, Nat.add_assoc, h, ← code, Nat.mod_eq_of_lt (dst).isLt]
    rw [decide_eq_false (by omega), e,
      show 2^b - 1 - r.toNat - (2^b - 1 - c.toNat) = (diff).toNat from by omega,
      BitVec.getLsbD_of_ge (val high) _ (by omega)]
    simp
  · have e : whereAt(a+b,b,src,diff) = high := by
      apply BitVec.eq_of_toNat_eq
      rw [add, add, BitVec.toNat_add, code, os, Nat.add_assoc, h, ← Nat.add_assoc, ← code,
        BitVec.toNat_add, lit, BitVec.toNat_ofNat, Nat.add_mod_mod]
    rw [decide_eq_true (by omega), e,
      show c.toNat + 1 + (2^b - 1 - r.toNat) = (diff).toNat from by omega]
    simp

theorem appBound (a b m n) (x : BitVec a) (y : BitVec b)
    (size : decide (m*2^b ≤ n ∧ n < 2^(a+b)) = true)
    (hx : ult a x (lit _ m) = yes) :
    ult _ (app a b x y) (lit _ n) = yes := by
  obtain ⟨hn,bnd⟩ := of_decide_eq_true size
  have h := Nat.mul_le_mul_right (2^b) (lt_of_below x hx)
  rw [Nat.succ_mul] at h
  rw [below_iff _ bnd, code]
  omega

end OAI.Tactic.RelationalAlgebra.Step
