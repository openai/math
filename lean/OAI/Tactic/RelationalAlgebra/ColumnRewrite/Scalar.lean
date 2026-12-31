module
public import OAI.Tactic.RelationalAlgebra.ColumnRewrite.Congruence

/-!
Peephole lemmas for the column IR. Similar scalar simplifications occur in
`SIMD.Reify.Optimize` in a different setting (semantics of reified `Tm` syntax with
bound variables); here the rules are directly on columns.
-/

public section
namespace OAI.Tactic.RelationalAlgebra.ColumnRewrite
open OAI.Tactic.SIMD

@[expose] def radix (w : Nat) := 1 <<< w
@[expose] def cut (w x : Nat) := x % radix w
theorem radix_eq (w : Nat) : radix w = 2^w := Nat.one_shiftLeft _

variable (n : Nat)

open Col

/-! Fold literals. Use simple Nat expressions on RHS for kernel reduction. -/

section
private theorem fold {n w a} {x : Col w} (h : ∀ i, (x i).toNat = a) :
    Same n x (lit w a) :=
  ⟨fun i _ => by rw [lit, BitVec.toNat_ofNat, ← h i, Nat.mod_eq_of_lt (BitVec.isLt _)]⟩

local macro "folding" : tactic =>
  `(tactic| (apply fold; intro; unfold cut; simp only [radix_eq]; rfl))

theorem foldApp (w k x y) :
    Same n (app w k (lit w x) (lit k y)) (lit (w+k) (cut w x <<< k ||| cut k y)) := by folding

theorem foldExtract (w s k x) :
    Same n (extract w s k (lit w x)) (lit k (cut k (cut w x >>> s))) := by folding

theorem foldNot (w x) :
    Same n (Col.not w (lit w x)) (lit w (radix w - 1 - cut w x)) := by
  apply fold; intro
  rw [Col.not, lit, BitVec.toNat_not, BitVec.toNat_ofNat, cut, radix_eq]

variable (w x y : Nat)
local notation "X" => lit w x
local notation "Y" => lit w y
local notation "a" => cut w x
local notation "b" => cut w y

theorem foldAnd : Same n (Col.and w X Y) (lit w (a &&& b)) := by folding
theorem foldOr : Same n (Col.or w X Y) (lit w (a ||| b)) := by folding
theorem foldXor : Same n (Col.xor w X Y) (lit w (a ^^^ b)) := by folding
theorem foldAdd : Same n (add w X Y) (lit w (cut w (a+b))) := by folding
theorem foldSub : Same n (sub w X Y) (lit w (cut w (radix w - b + a))) := by folding
theorem foldMul : Same n (mul w X Y) (lit w (cut w (a*b))) := by folding
theorem foldUdiv : Same n (udiv w X Y) (lit w (a/b)) := by folding
theorem foldUmod : Same n (umod w X Y) (lit w (a%b)) := by folding

theorem foldEq : Same n (Col.eq w X Y) (lit 1 (a == b).toNat) := by
  apply fold; intro
  rw [Col.eq, lit, lit, BitVec.toNat_ofBool]
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj]
  simp [cut, radix_eq]

theorem foldUlt : Same n (ult w X Y) (lit 1 (Nat.blt a b).toNat) := by
  apply fold; intro
  rw [ult, lit, lit, BitVec.toNat_ofBool]
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ult_iff_toNat_lt]
  simp [cut, radix_eq]

end

/-! Identities. -/

attribute [local simp] lit mux Col.not Col.and Col.or Col.xor Col.eq ult add sub mul udiv umod

theorem muxZero (w) (x y : Col w) : Same n (mux w (lit 1 0) x y) y :=
  same fun _ _ => by simp
theorem muxOne (w) (x y : Col w) : Same n (mux w (lit 1 1) x y) x :=
  same fun _ _ => by simp
theorem muxSelf (w) (c : Col 1) (x : Col w) : Same n (mux w c x x) x :=
  same fun _ _ => by simp
theorem muxNot (w) (c : Col 1) (x y : Col w) :
    Same n (mux w (Col.not 1 c) x y) (mux w c y x) :=
  same fun i _ => by rcases BitVec.eq_zero_or_eq_one (c i) with h|h <;> simp [h]

section

variable (w : Nat) (x y : Col w)
local notation "Z" => lit w 0
local notation "M" => lit w (radix w - 1)
local notation "N" => Col.not w x

@[local simp] private theorem ones : BitVec.ofNat w (radix w - 1) = BitVec.allOnes w := by
  rw [radix_eq]
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_allOnes]
  exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos w) (by decide))

local macro "obvious" : term => `(same fun _ _ => by simp)

theorem notNot : Same n (Col.not w N) x := obvious

theorem andComm : Same n (Col.and w x y) (Col.and w y x) :=
  same fun _ _ => BitVec.and_comm ..
theorem andSelf : Same n (Col.and w x x) x := obvious
theorem andNot : Same n (Col.and w x N) Z := obvious
theorem andZero : Same n (Col.and w x Z) Z := obvious
theorem andOnes : Same n (Col.and w x M) x := obvious

theorem orComm : Same n (Col.or w x y) (Col.or w y x) :=
  same fun _ _ => BitVec.or_comm ..
theorem orSelf : Same n (Col.or w x x) x := obvious
theorem orNot : Same n (Col.or w x N) M := obvious
theorem orZero : Same n (Col.or w x Z) x := obvious
theorem orOnes : Same n (Col.or w x M) M := obvious

theorem xorComm : Same n (Col.xor w x y) (Col.xor w y x) :=
  same fun _ _ => BitVec.xor_comm ..
theorem xorSelf : Same n (Col.xor w x x) Z := obvious
theorem xorNot : Same n (Col.xor w x N) M := same fun _ _ => by simp [← BitVec.not_xor_right]
theorem xorZero : Same n (Col.xor w x Z) x := obvious
theorem xorOnes : Same n (Col.xor w x M) N := obvious

theorem addComm : Same n (Col.add w x y) (Col.add w y x) :=
  same fun _ _ => BitVec.add_comm ..
theorem addZero : Same n (add w x Z) x := obvious

theorem mulComm : Same n (Col.mul w x y) (Col.mul w y x) :=
  same fun _ _ => BitVec.mul_comm ..
theorem mulZero : Same n (mul w x Z) Z := obvious

theorem eqComm : Same n (Col.eq w x y) (Col.eq w y x) :=
  same fun _ _ => by simp [BEq.comm]
theorem eqSelf : Same n (Col.eq w x x) (lit 1 1) := obvious
theorem ultSelf : Same n (ult w x x) (lit 1 0) := same fun _ _ => by simp [BitVec.ult]
theorem ultZero : Same n (ult w x Z) (lit 1 0) := same fun _ _ => by simp [BitVec.ult]
theorem ultOnes : Same n (ult w M x) (lit 1 0) :=
  same fun i _ => by
    have h : ¬(2^w - 1 < (x i).toNat) := by have := (x i).isLt; omega
    simp [BitVec.ult, h]

theorem subZero : Same n (sub w x Z) x := obvious
theorem subSelf : Same n (sub w x x) Z := obvious
theorem divZero : Same n (udiv w x Z) Z := same fun _ _ => by simp [BitVec.udiv_zero]
theorem zeroDiv : Same n (udiv w Z x) Z := same fun _ _ => by simp [BitVec.zero_udiv]
theorem modZero : Same n (umod w x Z) x := same fun _ _ => by simp [BitVec.umod_zero]
theorem zeroMod : Same n (umod w Z x) Z := same fun _ _ => by simp [BitVec.zero_umod]

end

/-! Width one specializations. -/

variable (x y : Col 1)
local notation "neg" => Col.not 1

local macro "oneBit " x:ident y:ident : term =>
  `(same fun i _ => by
    rcases BitVec.eq_zero_or_eq_one ($x i) with h|h <;>
      rcases BitVec.eq_zero_or_eq_one ($y i) with g|g <;>
      simp [h, g] <;> decide)

theorem muxX0 : Same n (mux 1 x y (lit 1 0)) (Col.and 1 x y) := oneBit x y
theorem muxX1 : Same n (mux 1 x y (lit 1 1)) (Col.or 1 (neg x) y) := oneBit x y
theorem mux0X : Same n (mux 1 x (lit 1 0) y) (Col.and 1 (neg x) y) := oneBit x y
theorem mux1X : Same n (mux 1 x (lit 1 1) y) (Col.or 1 x y) := oneBit x y
theorem eqBit : Same n (Col.eq 1 x y) (neg (Col.xor 1 x y)) := oneBit x y
theorem ultBit : Same n (ult 1 x y) (Col.and 1 (neg x) y) := oneBit x y
theorem addBit : Same n (add 1 x y) (Col.xor 1 x y) := oneBit x y
theorem subBit : Same n (sub 1 x y) (Col.xor 1 x y) := oneBit x y
theorem mulBit : Same n (mul 1 x y) (Col.and 1 x y) := oneBit x y
theorem divBit : Same n (udiv 1 x y) (Col.and 1 x y) := oneBit x y
theorem modBit : Same n (umod 1 x y) (Col.and 1 x (neg y)) := oneBit x y

end OAI.Tactic.RelationalAlgebra.ColumnRewrite
