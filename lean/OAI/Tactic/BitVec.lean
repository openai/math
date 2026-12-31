module

public import Init.Data.BitVec.Lemmas

/-!
# Bit vector identities for finite certificates

Concatenation packs an ordered pair, a set bit encodes truth, and shifting
a column right extracts a range of its bits.
-/

public section
namespace BitVec

theorem append_inj {w v : Nat} {a c : BitVec w} {b d : BitVec v} :
    a ++ b = c ++ d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    constructor
    · simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' v w) h
    · simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 v) h
  · rintro ⟨rfl, rfl⟩
    rfl

theorem ofBool_eq_one {b : Bool} : ofBool b = 1 ↔ b = true :=
  ofBool_eq_iff_eq (b' := true)

theorem extractLsb'_eq_ushiftRight {w n : Nat} (x : BitVec w) :
    x.extractLsb' n w = x >>> n := by
  rw [← setWidth_ushiftRight_eq_extractLsb]
  simp

end BitVec
