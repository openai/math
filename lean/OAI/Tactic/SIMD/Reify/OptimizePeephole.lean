module

public import OAI.Tactic.SIMD.Reify.OptimizeConstants

/-!
Identity rules and specializations to width one.
-/

public section

namespace OAI.Tactic.SIMD.Reify.Optimize

variable {Var Lut : Nat → Type}
local notation "T" => Tm Var Lut

theorem muxZero (w) (x y : T w) : Same y (.mux (.lit 1 0) x y) :=
  same fun _ _ => by rw [Tm.eval, Tm.eval]; rfl
theorem muxOne (w) (x y : T w) : Same x (.mux (.lit 1 1) x y) :=
  same fun _ _ => by rw [Tm.eval, Tm.eval]; rfl
theorem muxSelf (w) (c : T 1) (x : T w) : Same x (.mux c x x) := same fun _ _ => by simp [Tm.eval]

theorem muxNot (w) (c : T 1) (x y : T w) : Same (.mux c y x) (.mux (.not c) x y) :=
  same fun v l => by
    simp only [Tm.eval]
    rcases BitVec.eq_zero_or_eq_one (c.eval v l) with h|h <;> simp [h]

section

variable (w : Nat) (x y : Tm Var Lut w)
local notation "Z" => Tm.lit w 0
local notation "M" => Tm.lit w (radix w - 1)

private theorem ones : BitVec.ofNat w (radix w - 1) = BitVec.allOnes w := by
  rw [radix_eq]
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_allOnes]
  exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos w) (by decide))

local macro "obvious" : term => `(same fun _ _ => by simp [Tm.eval])
local macro "onesProof" : term => `(same fun _ _ => by simp [Tm.eval, ones])
local macro "via " h:term : term => `(same fun _ _ => by simp only [Tm.eval]; rw [$h:term])

theorem notNot : Same x (.not (.not x)) := obvious

theorem andComm : Same (.and y x) (.and x y) := via BitVec.and_comm
theorem andSelf : Same x (.and x x) := obvious
theorem andZero : Same Z (.and x Z) := obvious
theorem andOnes : Same x (.and x M) := onesProof

theorem orComm : Same (.or y x) (.or x y) := via BitVec.or_comm
theorem orSelf : Same x (.or x x) := obvious
theorem orZero : Same x (.or x Z) := obvious
theorem orOnes : Same M (.or x M) := onesProof

theorem xorComm : Same (.xor y x) (.xor x y) := via BitVec.xor_comm
theorem xorSelf : Same Z (.xor x x) := obvious
theorem xorZero : Same x (.xor x Z) := obvious
theorem xorOnes : Same (.not x) (.xor x M) := onesProof

theorem eqSelf : Same (.lit 1 1) (.eq x x) := obvious
theorem ultSelf : Same (.lit 1 0) (.ult x x) := same fun _ _ => by simp [Tm.eval, BitVec.ult]
theorem ultZero : Same (.lit 1 0) (.ult x Z) := same fun _ _ => by simp [Tm.eval, BitVec.ult]

theorem addComm : Same (.add y x) (.add x y) := via BitVec.add_comm
theorem addZero : Same x (.add x Z) := obvious
theorem subZero : Same x (.sub x Z) := obvious
theorem subSelf : Same Z (.sub x x) := obvious
theorem mulComm : Same (.mul y x) (.mul x y) := via BitVec.mul_comm
theorem mulZero : Same Z (.mul x Z) := obvious
theorem divZero : Same Z (.udiv x Z) := via BitVec.udiv_zero
theorem zeroDiv : Same Z (.udiv Z x) := via BitVec.zero_udiv
theorem modZero : Same x (.umod x Z) := via BitVec.umod_zero
theorem zeroMod : Same Z (.umod Z x) := via BitVec.zero_umod

end

/-! ## One bit -/

variable (x y : Tm Var Lut 1)

local macro "oneBit " x:ident y:ident : term =>
  `(same fun v l => by
    rcases BitVec.eq_zero_or_eq_one (Tm.eval v l $x) with h|h <;>
      rcases BitVec.eq_zero_or_eq_one (Tm.eval v l $y) with g|g <;>
      simp only [Tm.eval, ← BitVec.getLsbD_eq_getElem, h, g] <;> decide)

theorem muxX0 : Same (.and x y) (.mux x y (.lit 1 0)) := oneBit x y
theorem muxX1 : Same (.or (.not x) y) (.mux x y (.lit 1 1)) := oneBit x y
theorem mux0X : Same (.and (.not x) y) (.mux x (.lit 1 0) y) := oneBit x y
theorem mux1X : Same (.or x y) (.mux x (.lit 1 1) y) := oneBit x y
theorem eqBit : Same (.not (.xor x y)) (.eq x y) := oneBit x y
theorem ultBit : Same (.and (.not x) y) (.ult x y) := oneBit x y
theorem addBit : Same (.xor x y) (.add x y) := oneBit x y
theorem subBit : Same (.xor x y) (.sub x y) := oneBit x y
theorem mulBit : Same (.and x y) (.mul x y) := oneBit x y
theorem divBit : Same (.and x y) (.udiv x y) := oneBit x y
theorem modBit : Same (.and x (.not y)) (.umod x y) := oneBit x y

end OAI.Tactic.SIMD.Reify.Optimize
