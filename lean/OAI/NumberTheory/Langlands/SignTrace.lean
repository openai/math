module

public import OAI.NumberTheory.Langlands.GeoSign
import OAI.NumberTheory.Langlands.FRep.Invariants
import OAI.NumberTheory.Langlands.FRep.Basic

/-!
# The real traces
-/

public section

open NumberField OAI.NumberTheory.Langlands.NumberField Module

namespace OAI.NumberTheory.Langlands

variable {k : Type} [Field k]

section involution

variable [CharZero k] {V : Type} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]

theorem twice_finrank_invariants {s : End k V} (h : s ^ 2 = 1) :
    2 * (finrank k (s.eigenspace 1) : k) = finrank k V + LinearMap.trace k V s := by
  have hp : LinearMap.IsProj (s.eigenspace 1) ((2 : k)⁻¹ • (1 + s)) := by
    constructor
    · intro x
      rw [End.mem_eigenspace_iff, one_smul, LinearMap.smul_apply, map_smul,
        LinearMap.add_apply, End.one_apply, map_add, ← End.mul_apply, ← pow_two, h,
        End.one_apply, add_comm x]
    · intro x hx
      rw [End.mem_eigenspace_iff, one_smul] at hx
      rw [LinearMap.smul_apply, LinearMap.add_apply, End.one_apply, hx,
        ← two_smul k, inv_smul_smul₀ (by norm_num : (2 : k) ≠ 0)]
  rw [← hp.trace, map_smul, map_add, LinearMap.trace_one, smul_eq_mul,
    mul_inv_cancel_left₀ (by norm_num : (2 : k) ≠ 0)]

theorem twice_finrank_anti {s : End k V} (h : s ^ 2 = 1) :
    2 * (finrank k (s.eigenspace (-1)) : k) = finrank k V - LinearMap.trace k V s := by
  have eq : (-s).eigenspace 1 = s.eigenspace (-1) := by
    ext; simp [neg_eq_iff_eq_neg]
  rw [← eq, twice_finrank_invariants (by simpa), map_neg, sub_eq_add_neg]

end involution

namespace FRep

open Langlands

variable {F : Type} [Field F] [NumberField F]
  (X : FRep k (AbsGal F)) (v : InfinitePlace F)

theorem plusDim_eq : X.plusDim v = finrank k (End.eigenspace (X.ρ v.galConj) 1) := by
  let S : Submodule k X := (X.galRes v.loc).ρ.invariants
  have h : S = End.eigenspace (X.ρ v.galConj) 1 := by
    ext x
    rw [End.mem_eigenspace_iff, one_smul]
    change (∀ g, X.ρ (v.loc.galMap g) x = x) ↔ _
    constructor
    · exact fun h => h _
    · intro h g
      rcases AbsGal.eq_one_or_archConj g with rfl|rfl
      · rw [map_one, map_one, End.one_apply]
      exact h
  rw [← h]
  exact (X.galRes v.loc).homDim_one

variable [CharZero k]

theorem twice_plusDim :
    2 * (X.plusDim v : k) = X.dim + X.char v.galConj := by
  rw [plusDim_eq]
  exact twice_finrank_invariants (s := X.ρ v.galConj) (by rw [← map_pow, v.galConj_sq, map_one])

theorem twice_minusDim :
    2 * (X.minusDim v : k) = X.dim - X.char v.galConj :=
  twice_finrank_anti (s := X.ρ v.galConj) (by rw [← map_pow, v.galConj_sq, map_one])

theorem plus_add_minus : X.plusDim v + X.minusDim v = X.dim := by
  apply Nat.cast_injective (R := k)
  rw [Nat.cast_add]
  apply mul_left_cancel₀ (two_ne_zero' k)
  rw [mul_add, twice_plusDim, twice_minusDim]
  ring

theorem char_galConj : X.char v.galConj = X.plusDim v - (X.minusDim v : k) := by
  apply mul_left_cancel₀ (two_ne_zero' k)
  rw [mul_sub, twice_plusDim, twice_minusDim]
  ring

theorem _root_.OAI.NumberTheory.Langlands.NumberField.InfinitePlace.galConj_of_complex (h : absDegree v.Comp = 2) :
    v.galConj = 1 := by
  rw [InfinitePlace.galConj, AbsGal.eq_one_of_complex h (AbsGal.archConj _), map_one]

theorem plusDim_complex (h : absDegree v.Comp = 2) : X.plusDim v = X.dim := by
  apply Nat.cast_injective (R := k)
  apply mul_left_cancel₀ (two_ne_zero' k)
  rw [twice_plusDim, v.galConj_of_complex h, char_one_group, two_mul]

theorem minusDim_complex (h : absDegree v.Comp = 2) : X.minusDim v = 0 := by
  have := X.plus_add_minus v
  rw [X.plusDim_complex v h] at this
  omega

end FRep
end OAI.NumberTheory.Langlands
