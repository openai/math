module

public import OAI.Tactic.BitVec
public import OAI.Tactic.SIMD.Reify.OptimizeConstants

/-!
Shift by literal; multiplication and division by powers of two.
-/

public section

namespace OAI.Tactic.SIMD.Reify.Optimize

variable {Var Lut : Nat → Type}
local notation "T" => Tm Var Lut

theorem zeroShl (w k) (y : T k) : Same (.lit w 0) (.shl (.lit w 0) y) :=
  same fun _ _ => by simp [Tm.eval, BitVec.zero_shiftLeft]

theorem zeroLshr (w k) (y : T k) : Same (.lit w 0) (.lshr (.lit w 0) y) :=
  same fun _ _ => by simp [Tm.eval, BitVec.zero_ushiftRight]

private theorem val {k n} (h : Nat.blt n (radix k) = true) :
    (BitVec.ofNat k n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  simpa [radix_eq] using h

theorem shlLarge (w k n : Nat) (x : T w) (h : n.blt (radix k) = true) (h' : w.ble n = true) :
    Same (.lit w 0) (.shl x (.lit k n)) :=
  same fun _ _ => by
    simp only [Tm.eval, val h]
    rw [BitVec.shiftLeft_eq_zero (by simpa using h')]

theorem shlLit (w k n : Nat) (x : T w) (h : n.blt (radix k) = true) (h' : n.blt w = true) :
    Same (.app (.extract 0 (w-n) x) (.lit n 0)) (.shl x (.lit k n)) :=
  ⟨fun _ _ => by
    simp only [Tm.eval, val h]
    rw [BitVec.shiftLeft_eq_concat_of_lt (by simpa using h'), BitVec.toNat_cast]⟩

theorem lshrLit (w k n : Nat) (x : T w) (h : n.blt (radix k) = true) :
    Same (.extract n w x) (.lshr x (.lit k n)) :=
  same fun _ _ => by simp only [Tm.eval, val h, BitVec.extractLsb'_eq_ushiftRight]

private theorem valPow (w n) : BitVec.ofNat w (radix n) = BitVec.twoPow w n := by
  rw [← BitVec.toNat_inj, BitVec.toNat_twoPow, BitVec.toNat_ofNat, radix_eq]

theorem mulPow (w n : Nat) (x : T w) (h : n.blt w = true) :
    Same (.app (.extract 0 (w-n) x) (.lit n 0)) (.mul x (.lit w (radix n))) :=
  ⟨fun _ _ => by
    simp only [Tm.eval, valPow, BitVec.mul_twoPow_eq_shiftLeft]
    rw [BitVec.shiftLeft_eq_concat_of_lt (by simpa using h), BitVec.toNat_cast]⟩

theorem divPow (w n : Nat) (x : T w) (h : n.blt w = true) :
    Same (.extract n w x) (.udiv x (.lit w (radix n))) :=
  same fun _ _ => by
    simp only [Tm.eval, valPow, BitVec.extractLsb'_eq_ushiftRight]
    rw [BitVec.udiv_twoPow_eq_of_lt (by simpa using h)]

theorem modPow (w n : Nat) (x : T w) (h : n.blt w = true) :
    Same (.app (.lit (w-n) 0) (.extract 0 n x)) (.umod x (.lit w (radix n))) :=
  ⟨fun _ _ => by
    simp only [Tm.eval, valPow, BitVec.toNat_umod]
    rw [BitVec.toNat_twoPow_of_lt (by simpa using h)]
    simp⟩

end OAI.Tactic.SIMD.Reify.Optimize
