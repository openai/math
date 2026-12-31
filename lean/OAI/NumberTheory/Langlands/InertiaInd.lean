module

public import OAI.NumberTheory.Langlands.WeilDegree.Degree
public import OAI.NumberTheory.Langlands.FixedInd
public import OAI.NumberTheory.Langlands.RootsExpand
import OAI.NumberTheory.Langlands.InductionCycleFormula
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Inertia invariants and Euler polynomials of induction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands

open Function WeilDegree

variable {k : Type} [Field k]
  {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]
  {W' : Type*} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  {f : W' →* W}

private theorem deg_surj : Surjective (degHom W) :=
  fun n => (deg_surjective n.toAdd).imp fun _ h => congr_arg Multiplicative.ofAdd h

local instance : (degHom W).range.FiniteIndex :=
  finiteIndex_range_of_surjective deg_surj

namespace WeilDegree.Compatible

variable (hf : Compatible f)

/-- Map induced by f on degree. -/
def degMap : Multiplicative ℤ →* Multiplicative ℤ :=
  powMonoidHom hf.d

theorem toAdd_degMap (x) : (hf.degMap x).toAdd = hf.d * x.toAdd := by
  simp [degMap]

theorem degMap_comp : (degHom W).comp f = hf.degMap.comp (degHom W') := by
  ext x
  simp [hf.deg_eq, toAdd_degMap]

theorem degMap_injective : Injective hf.degMap := by
  intro x y h
  have : (hf.d : ℤ) ≠ 0 := by exact_mod_cast hf.d_pos.ne'
  apply Multiplicative.toAdd.injective
  apply mul_left_cancel₀ this
  rw [← hf.toAdd_degMap, ← hf.toAdd_degMap, h]

theorem mem_range_degMap (x) : x ∈ hf.degMap.range ↔ (hf.d : ℤ) ∣ x.toAdd := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [toAdd_degMap]; exact dvd_mul_right _ _
  · rintro ⟨y,h⟩
    refine ⟨.ofAdd y, Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_degMap, h]
    rfl

theorem index_range_degMap : hf.degMap.range.index = hf.d := by
  have : hf.degMap.range = (AddSubgroup.zmultiples (hf.d : ℤ)).toSubgroup := by
    ext x
    rw [mem_range_degMap]
    exact (Int.mem_zmultiples_iff ..).symm
  rw [this]
  change (AddSubgroup.zmultiples (hf.d : ℤ)).index = _
  rw [Int.index_zmultiples, Int.natAbs_natCast]

instance : hf.degMap.range.FiniteIndex :=
  ⟨by rw [index_range_degMap]; exact hf.d_pos.ne'⟩

theorem index_sup_inertia : (f.range ⊔ inertia W).index = hf.d := by
  have : ((degHom W).comp f).range = hf.degMap.range := by
    rw [hf.degMap_comp, ← MonoidHom.map_range, (degHom W').range_eq_top_of_surjective deg_surj,
      ← MonoidHom.range_eq_map]
  have hh := congr_arg Subgroup.index this
  rwa [← MonoidHom.map_range, Subgroup.index_map,
    (degHom W).range_eq_top_of_surjective deg_surj, Subgroup.index_top, mul_one,
    hf.index_range_degMap] at hh

theorem index_range : f.range.index = f.range.relIndex (inertia W) * hf.d := by
  rw [← relIndex_sup_normal, ← hf.index_sup_inertia]
  exact (Subgroup.relIndex_mul_index le_sup_left).symm

end WeilDegree.Compatible

namespace FRep

open Extensions

variable [f.range.FiniteIndex] (X : FRep k W') (hf : Compatible f)

theorem fixedDim_ind_inertia :
    (X.ind f).fixedDim (inertia W) = hf.d * X.fixedDim (inertia W') := by
  have : (inertia W).comap f = inertia W' := by
    ext; exact hf.inertia_iff
  rw [fixedDim_ind, hf.index_sup_inertia, this]

theorem char_fixed_ind_inertia (n : ℕ) :
    ((X.ind f).fixed (inertia W)).char ((frob W)⁻¹ ^ n) =
      if hf.d ∣ n then hf.d * (X.fixed (inertia W')).char ((frob W')⁻¹ ^ (n / hf.d)) else 0 := by
  let g := Multiplicative.ofAdd (-1 : ℤ)
  have h (m : ℕ) (hm : g ^ m ∈ hf.degMap.range) : hf.d ∣ m := by
    rw [← Int.natCast_dvd_natCast]
    simpa [g] using (hf.mem_range_degMap _).mp hm
  have hd : hf.degMap g = g ^ hf.d := rfl
  unfold inertia
  rw [(X.fixed_ker_ind_square f deg_surj _ _ hf.degMap_comp).char,
    (X.fixed_ker_iso _ deg_surj).char, char_comp, char_comp, map_pow, map_pow]
  simp only [degHom_apply, deg_inv, deg_frob]
  exact char_ind_transitive _ hf.degMap_injective hf.index_range_degMap.symm hd h n

variable [CharZero k]

theorem charpoly_fixed_ind_inertia :
    ((X.ind f).fixed (inertia W)).charpoly (frob W)⁻¹ =
      Polynomial.expand k hf.d ((X.fixed (inertia W')).charpoly (frob W')⁻¹) :=
  charpoly_eq_expand_of_trace _ _ hf.d_pos _ _ (X.char_fixed_ind_inertia hf)

theorem euler_fixed_ind_inertia :
    ((X.ind f).fixed (inertia W)).euler (frob W)⁻¹ =
      Polynomial.expand k hf.d ((X.fixed (inertia W')).euler (frob W')⁻¹) :=
  euler_eq_expand_of_trace _ _ hf.d_pos _ _ (X.char_fixed_ind_inertia hf)

theorem roots_fixed_ind_inertia [IsAlgClosed k] :
    ((X.ind f).fixed (inertia W)).roots (frob W)⁻¹ =
      ((X.fixed (inertia W')).roots (frob W')⁻¹).expandRoots hf.d :=
  roots_eq_expand_of_trace _ _ hf.d_pos _ _ (X.char_fixed_ind_inertia hf)

end FRep
end OAI.NumberTheory.Langlands
