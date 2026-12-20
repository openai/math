module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Index

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local

open Subgroup

variable {X : Type} [CommGroup X]
    (D N : X →* X)

lemma step (P : Subgroup X) (hP : P.index ≠ 0)
    (hD : P.comap D = P ⊔ D.ker) (h : N.ker = D.range)
    (hN : N.range ≤ D.ker) (hNP : P.map N ≤ P) :
    N.range.relIndex D.ker = (P.map N).relIndex (P ⊓ D.ker) := by
  have key : (P.map N).relIndex N.range = P.relIndex D.ker := by
    rw [← index_comap, comap_map_eq, h]
    have hz : P.relIndex D.range ≠ 0 := mt index_eq_zero_of_relIndex_eq_zero hP
    apply mul_left_cancel₀ hz
    conv_rhs =>
      rw [← index_comap, hD, mul_comm, ← relIndex_sup_left, relIndex_mul_index le_sup_left]
    rw [← relIndex_sup_left, relIndex_mul_index le_sup_left]
  have le : P.map N ≤ P ⊓ D.ker := le_inf hNP ((P.map_le_range N).trans hN)
  have hz : P.relIndex D.ker ≠ 0 := mt index_eq_zero_of_relIndex_eq_zero hP
  apply mul_left_cancel₀ hz
  conv_rhs =>
    rw [mul_comm, ← inf_relIndex_right P, relIndex_mul_relIndex _ _ _ le inf_le_right]
  rw [← key, relIndex_mul_relIndex _ _ _ (map_le_range ..) hN]

lemma span_relIndex (H : Subgroup X) (x : X) (d : ℕ)
    (h : ∀ n : ℤ, x ^ n ∈ H ↔ (d : ℤ) ∣ n) : H.relIndex (zpowers x) = d := by
  have e : zpowers x = (zpowersHom X x).range := rfl
  have a : H.comap (zpowersHom X x) = AddSubgroup.toSubgroup (.zmultiples (d : ℤ)) := by
    ext n
    change x ^ n.toAdd ∈ H ↔ n.toAdd ∈ AddSubgroup.zmultiples (d : ℤ)
    rw [h, Int.mem_zmultiples_iff]
  rw [e, ← index_comap, a, AddSubgroup.index_toSubgroup, Int.index_zmultiples, Int.natAbs_natCast]

/-- Both Tate groups vanish on U. -/
structure Dry (U : Subgroup X) : Prop where
  downD : ∀ x ∈ U, D x ∈ U
  downN : ∀ x ∈ U, N x ∈ U
  upD : ∀ x ∈ U, N x = 1 → x ∈ U.map D
  upN : ∀ x ∈ U, D x = 1 → x ∈ U.map N

lemma norm_index (h : N.ker = D.range) (hN : N.range ≤ D.ker)
    (d : ℕ) (hd : d ≠ 0)
    (x : X) (hx : D x = 1) (hxN : N x = x ^ d)
    (U : Subgroup X) (dry : Dry D N U)
    (small : ∀ i : ℤ, x ^ i ∈ U → i = 0)
    (fin : (U ⊔ zpowers x).index ≠ 0) :
    N.range.relIndex D.ker = d := by
  let P := U ⊔ zpowers x
  have up : U ≤ P := le_sup_left
  have xp : zpowers x ≤ P := le_sup_right
  have xp' : x ∈ P := xp (mem_zpowers _)
  have pp : P.map N ≤ P :=
    map_le_iff_le_comap.mpr (sup_le
      (fun _ hy ↦ up (dry.downN _ hy))
      (zpowers_le.mpr (by rw [mem_comap, hxN]; exact pow_mem xp' _)))
  have hcom : P.comap D = P ⊔ D.ker := by
    refine le_antisymm ?_ (sup_le
      (sup_le (fun _ hy ↦ up (dry.downD _ hy))
        (zpowers_le.mpr (by rw [mem_comap, hx]; exact P.one_mem)))
      (fun _ hy ↦ by rw [mem_comap, D.mem_ker.mp hy]; exact P.one_mem))
    intro y hy
    obtain ⟨u, hu, _, ⟨j, rfl⟩, e⟩ := mem_sup.mp hy
    have n : N (D y) = 1 := N.mem_ker.mp (h.symm ▸ ⟨y, rfl⟩)
    have je : (d : ℤ) * j = 0 := by
      apply small
      have n' := n
      change u * (x ^ j) = D y at e
      rw [← e, map_mul, map_zpow, hxN] at n'
      rw [zpow_mul, zpow_natCast, eq_inv_of_mul_eq_one_right n']
      exact U.inv_mem (dry.downN _ hu)
    have hyU : D y ∈ U := by
      simpa [← e, (mul_eq_zero.mp je).resolve_left (by exact_mod_cast hd)]
    rw [← comap_map_eq]
    exact map_mono up (dry.upD _ hyU n)

  have eig : P ⊓ D.ker = P.map N ⊔ zpowers x := by
    refine le_antisymm ?_ (sup_le (le_inf pp ((P.map_le_range _).trans hN))
      (le_inf xp (zpowers_le.mpr hx)))
    rintro y ⟨hy, dy⟩
    obtain ⟨u, hu, j, hj, rfl⟩ := mem_sup.mp hy
    have dj : D j = 1 := show j ∈ D.ker from (zpowers_le.mpr hx) hj
    have du : D u = 1 := by simpa [dj] using D.mem_ker.mp dy
    exact mem_sup.mpr ⟨_, map_mono up (dry.upN _ hu du), _, hj, rfl⟩

  rw [step D N P fin hcom h hN pp, eig, relIndex_sup_left]
  refine span_relIndex _ _ _ (fun i ↦ ?_)
  constructor
  · rintro ⟨y, hy, e⟩
    obtain ⟨u, hu, _, ⟨j, rfl⟩, rfl⟩ := mem_sup.mp hy
    refine ⟨j, sub_eq_zero.mp (small _ ?_)⟩
    rw [zpow_sub, zpow_mul, zpow_natCast, ← hxN, ← map_zpow, ← e, map_mul, mul_inv_cancel_right]
    exact dry.downN _ hu
  · rintro ⟨j, rfl⟩
    rw [zpow_mul, zpow_natCast, ← hxN, ← map_zpow]
    exact ⟨_, zpow_mem xp' _, rfl⟩
