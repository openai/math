module

public import OAI.NumberTheory.Langlands.ZHatBasic
public import Mathlib.GroupTheory.Index

/-!
# Index of the power image on profinite integers
-/

public section
namespace OAI.NumberTheory.Langlands.ZHat

lemma mod_zero_iff_multiple (n : ℕ) [NeZero n] (z : ZHat) :
    toZMod n z = 0 ↔ (n : ZHat) ∣ z := by
  refine ⟨?_, ?_⟩
  · induction z using denseRange_natCast.induction_on with
    | hp =>
      simp only [imp_iff_not_or, Set.ofPred_or]
      refine IsClosed.union ?_ ?_
      · exact (isClosed_discrete {x : ZMod n | x ≠ 0}).preimage (continuous_toZMod n)
      · simpa [Set.range, dvd_def, eq_comm] using
          (isCompact_range (continuous_const.mul continuous_id :
            Continuous fun x : ZHat => (n : ZHat) * x)).isClosed
    | ih z =>
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
      exact fun h => Nat.cast_dvd_cast h
  · rintro ⟨z, rfl⟩
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]

lemma index_pow (n : ℕ) [NeZero n] :
    (powMonoidHom (α := Multiplicative ZHat) n).range.index = n := by
  let f := (toZMod n).toAddMonoidHom.toMultiplicative
  have h : f.ker = (powMonoidHom n).range := by
    ext z
    change toZMod n z.toAdd = 0 ↔ ∃ x : ZHat, n • x = z.toAdd
    rw [mod_zero_iff_multiple]
    simp only [dvd_def, nsmul_eq_mul, eq_comm]
  rw [← h, Subgroup.index_ker, f.range_eq_top.mpr (toZMod_surjective n),
    Subgroup.card_top]
  change Nat.card (ZMod n) = n
  rw [Nat.card_eq_fintype_card,ZMod.card]

end OAI.NumberTheory.Langlands.ZHat
