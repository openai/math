module

public import OAI.NumberTheory.Langlands.PowerUnits

/-!
# Index of the unit filtration
-/

public section
noncomputable section

open Function

namespace OAI.NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private theorem one_le (z : WithTop ℤ) : 1 ≤ z ↔ 0 < z := by
  induction z with
  | top => exact iff_of_true le_top (WithTop.coe_lt_top _)
  | coe z =>
    change ((1 : ℤ) : WithTop ℤ) ≤ _ ↔ ((0 : ℤ) : WithTop ℤ) < _
    rw [WithTop.coe_le_coe, WithTop.coe_lt_coe]
    omega

open IsLocalRing in
theorem relIndex_unitFiltration_one :
    (unitFiltration K 1).relIndex (unitFiltration K 0) = resCard K - 1 := by
  let i : unitFiltration K 0 →* integers K :=
    ⟨⟨fun x => ⟨x.val, x.prop.1.le⟩, rfl⟩, fun _ _ => rfl⟩
  let f := ((residue _).toMonoidHom.comp i).toHomUnits
  have hs : Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := residue_surjective (y : resField K)
    have h : ‖x.val‖ = 1 := by
      refine le_antisymm x.prop ?_
      by_contra! hn
      rw [← integers.mem_maximalIdeal, ← residue_eq_zero_iff, hx] at hn
      exact y.ne_zero hn
    exact ⟨⟨Units.mk0 _ (norm_pos_iff.mp (h ▸ one_pos)), mem_unitFiltration_zero.mpr h⟩, Units.ext hx⟩
  have e : (unitFiltration K 1).subgroupOf (unitFiltration K 0) = f.ker := by
    ext x
    rw [MonoidHom.mem_ker, Units.ext_iff]
    change x.val ∈ unitFiltration K 1 ↔ residue _ (i x) = 1
    rw [mem_unitFiltration_of_pos one_pos, Nat.cast_one, one_le, ord_pos,
      ← map_one (residue _), ← sub_eq_zero, ← map_sub, residue_eq_zero_iff, integers.mem_maximalIdeal]
    rfl
  rw [Subgroup.relIndex, e]
  exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hs).toEquiv).trans
    (Nat.card_units _)

theorem relIndex_unitFiltration_succ (n : ℕ) :
    (unitFiltration K (n+1)).relIndex (unitFiltration K 0) =
      (resCard K - 1) * resCard K ^ n := by
  rw [← Subgroup.relIndex_mul_relIndex _ (unitFiltration K 1) _
    (unitFiltration_antitone K (Nat.succ_pos _)) (unitFiltration_antitone K (Nat.zero_le _)),
    relIndex_unitFiltration_one, Nat.succ_eq_add_one, add_comm n, relIndex_unitFiltration K one_pos, mul_comm]

end OAI.NumberTheory.Langlands
