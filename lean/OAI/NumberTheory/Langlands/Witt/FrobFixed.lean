module

public import OAI.NumberTheory.Langlands.WittFrobenius
import Mathlib.FieldTheory.Finite.Basic

/-! Frobenius-fixed Witt and Laurent vectors are p-adic. -/

public section

namespace OAI.NumberTheory.Langlands.Witt

open AG

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [ZeroCast k p] [PerfectRing k p]

lemma frob_fixed_iff (x : WittVector p k) :
    frob x = x ↔ x ∈ Set.range (algebraMap ℤ_[p] (WittVector p k)) := by
  refine ⟨fun h => ?_, by rintro ⟨_,rfl⟩; exact frob_algebraMap _⟩
  let f : ZMod p →+* k := ZMod.castHom dvd_char k
  have hc := ZeroCast.charP k p
  have hi (i) : x.coeff i ∈ f.fieldRange :=
    bot_le (a := f.fieldRange) ((Subfield.mem_bot_iff_pow_eq_self k p).mpr
      (congrArg (fun z => z.coeff i) h))
  choose y hy using hi
  obtain ⟨a,ha⟩ := (padicCoeff p).surjective (WittVector.mk _ y)
  refine ⟨a, ?_⟩
  change WittVector.map f (padicCoeff p a) = _
  rw [ha]
  ext i
  exact hy i

namespace Laurent

lemma frob_fixed_iff (x : Laurent p k) :
    frob x = x ↔ x ∈ Set.range (algebraMap ℚ_[p] (Laurent p k)) := by
  refine ⟨fun h => ?_, by rintro ⟨_,rfl⟩; exact frob_algebraMap _⟩
  obtain ⟨n,-,y,hy⟩ := x.exists_clear 0
  have : Witt.frob y = y := of_injective (by
    rw [← laurent_frob_of, ← hy, map_mul, h, map_pow, map_natCast])
  obtain ⟨a,rfl⟩ := (Witt.frob_fixed_iff y).mp this
  rw [← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p]] at hy
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨algebraMap _ _ a / p^n, (isUnit_p.pow n).mul_right_cancel ?_⟩
  conv_lhs =>
    rhs
    rw [← map_natCast (algebraMap ℚ_[p] (Laurent p k)), ← map_pow]
  rw [← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ hp), hy]

end Laurent
end OAI.NumberTheory.Langlands.Witt
