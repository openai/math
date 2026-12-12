module

public import OAI.NumberTheory.Transcendence.Eff.Arithmetic
public import OAI.NumberTheory.Transcendence.Eff.Matrix
public import Mathlib.Data.ZMod.ValMinAbs

/-! # Effective operations on ZMod -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u

@[effect] theorem can_zmod_val :
    Can (INPUT n, getE (@ZMod.val n)) := by
  eff_intro n
  eff_destruct! n with [] [m]
  · eff_change getE Int.natAbs
    eff
  · eff_change getE (@Fin.val (m+1))
    eff

theorem getE_zmod_eq {n : ℕ} [NeZero n] (x : ZMod n) : getE x = getE x.val := by
  cases n
  · exact (NeZero.ne 0 rfl).elim
  · rfl

@[effect] theorem can_zmod_intCast :
    Can (INPUT n, getE (Int.cast (R := ZMod n))) := by
  eff_intro n x
  eff_destruct! n with [] [m]
  · eff_change getE x
    eff
  · rw [getE_zmod_eq]
    eff_via Int.toNat (x % ((m+1 : ℕ) : ℤ))
    · eff
    · rw [← ZMod.val_intCast, Int.toNat_natCast]

@[effect] theorem can_zmod_cast :
    Can (ALL (R : Type u) [ERep R] [AddGroupWithOne R],
      getE (Int.cast (R := R)) ⟶ₑ INPUT n, getE (@ZMod.cast R _ n)) := by
  eff_intro' R n
  eff_destruct! n with [] [m]
  · eff_change getE (Int.cast (R := R))
    eff
  · eff_intro x
    eff_via ((x.val : ℤ) : R)
    · eff
    · rw [Int.cast_natCast, ZMod.cast_eq_val]

@[effect] theorem can_zmod_castHom :
    Can (ALL (R : Type u) [ERep R] [Ring R],
      getE (Int.cast (R := R)) ⟶ₑ INPUT n, ALL (m : ℕ) [CharP R m] (h : m ∣ n),
      getE (ZMod.castHom h R)) := by
  eff_intro' R n m h
  eff_change getE (@ZMod.cast R _ n)
  eff

@[effect] theorem can_zmod_algebraMap :
    Can (ALL (R : Type u) [ERep R] [Semiring R],
      INPUT n, ALL [Algebra (ZMod n) R],
      semiringOps R ⟶ₑ ALL [NeZero n], getE (algebraMap (ZMod n) R)) := by
  eff_intro' R n x
  eff_via (x.val : R)
  · eff
  · rw [← map_natCast (algebraMap (ZMod n) R), ZMod.natCast_zmod_val]

@[effect] theorem can_zmod_algebraMap_ring :
    Can (ALL (R : Type u) [ERep R] [Ring R],
      getE (Int.cast (R := R)) ⟶ₑ
      INPUT n, ALL [Algebra (ZMod n) R], getE (algebraMap (ZMod n) R)) := by
  eff_intro' R n x
  eff_via ((x.cast : ℤ) : R)
  · eff
  · rw [← map_intCast (algebraMap (ZMod n) R), ZMod.intCast_zmod_cast]

@[effect] theorem can_zmod_ops :
    Can (INPUT n, ringOps (ZMod n)) := by
  eff_intro n
  eff_split
  · eff_split
    · eff_split
      · rw [← Int.cast_zero (R := ZMod n)]
        eff
      · eff_intro x y
        eff_via ((x.cast + y.cast : ℤ) : ZMod n)
        · eff
        · rw [Int.cast_add, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast]
    · eff_split
      · rw [← Int.cast_one (R := ZMod n)]
        eff
      · eff_intro x y
        eff_via ((x.cast * y.cast : ℤ) : ZMod n)
        · eff
        · rw [Int.cast_mul, ZMod.intCast_zmod_cast, ZMod.intCast_zmod_cast]
  · eff_intro x
    eff_via ((-x.cast : ℤ) : ZMod n)
    · eff
    · rw [Int.cast_neg, ZMod.intCast_zmod_cast]

@[effect] theorem can_zmod_eq :
    Can (INPUT n, decEqE (ZMod n)) := by
  eff_intro n
  eff_destruct! n with [] [m]
  · eff_change decEqE ℤ
    eff
  · eff_change decEqE (Fin (m+1))
    eff

@[effect] theorem can_zmod_listAll :
    Can (INPUT n, ALL [NeZero n], listAll (ZMod n)) := by
  eff_intro n _
  eff_destruct! n with [] [m]
  · eff_abort; exact NeZero.ne 0 rfl
  · eff_change listAll (Fin (m+1))
    eff

@[effect] theorem can_zmod_enum :
    Can (INPUT n, enumerate (ZMod n)) := by
  eff_intro n
  eff_enum Int.cast
  · exact fun x => ⟨_, ZMod.intCast_zmod_cast x⟩
  · eff
  · eff

@[effect] theorem can_zmod_valMinAbs :
    Can (INPUT n, getE (@ZMod.valMinAbs n)) := by
  eff_intro n
  eff_destruct! n with [] [m]
  · eff_change getE (@id ℤ)
    eff
  · eff_intro x
    rw [ZMod.valMinAbs_def_pos]
    eff

@[effect] theorem eff_int_isUnit : Eff (@IsUnit ℤ _) := by
  eff_intro x
  rw [Int.isUnit_iff]
  eff

@[effect] theorem can_zmod_isUnit :
    Can (INPUT n, getE (@IsUnit (ZMod n) _)) := by
  eff_intro n
  eff_destruct! n with [] [m]
  · eff_change getE (@IsUnit ℤ _)
    eff
  · eff

set_option synthInstance.maxSize 512 in
@[effect] theorem eff_nat_xgcdAux : Eff Nat.xgcdAux := by
  eff_rec ih on r => r
  eff_intro s t r' s' t'
  eff_cases h : r = 0
  · eff
  · rw [h, Nat.xgcd_zero_left]
    eff
  · have pos := Nat.pos_of_ne_zero h
    rw [Nat.xgcdAux_rec pos]
    eff_apply ih _ (Nat.mod_lt r' pos) <;> eff

@[effect] theorem eff_nat_xgcd : Eff Nat.xgcd := by
  unfold Nat.xgcd
  eff

@[effect] theorem eff_nat_gcdA : Eff Nat.gcdA := by
  unfold Nat.gcdA
  eff

@[effect] theorem eff_nat_gcdB : Eff Nat.gcdB := by
  unfold Nat.gcdB
  eff

@[effect] theorem can_zmod_inv :
    Can (INPUT n, getE (fun x : ZMod n => x⁻¹)) := by
  eff_intro n
  eff_destruct! n with [] [m]
  · eff_change getE Int.sign
    eff
  · eff_intro x
    eff_change getE ((Nat.gcdA x.val (m+1) : ℤ) : ZMod (m+1))
    eff

example : Can (INPUT n,
    enumRing (ZMod n) ∧ₑ getE (fun x : ZMod n => x⁻¹) ∧ₑ
    getE (fun A : Matrix Bool Bool (ZMod n) => A⁻¹)) := by eff

end OAI.NumberTheory.Transcendence.Effective
