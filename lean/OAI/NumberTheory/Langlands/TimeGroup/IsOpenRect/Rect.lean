module

public import OAI.NumberTheory.Langlands.JordanTime

/-! Translations and inversion of elementary open rectangles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

namespace TimeGroup.IsOpenRect

open Multiplicative

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  {s t : Set (TimeGroup G)}

theorem inter (hs : IsOpenRect s) (ht : IsOpenRect t) : IsOpenRect (s ∩ t) := by
  obtain ⟨a, b, u, hu, hu', rfl⟩ := hs
  obtain ⟨c, d, v, hv, hv', rfl⟩ := ht
  exact ⟨a ⊔ c, b ⊓ d, u ∩ v, hu.inter hv, hu'.inter hv', by
    rw [prod_inter_prod, ← preimage_inter, Ioo_inter_Ioo]⟩

theorem preimage_mul_left (hs : IsOpenRect s) (z : TimeGroup G) :
    IsOpenRect ((z * ·) ⁻¹' s) := by
  obtain ⟨a, b, u, hu, hu', rfl⟩ := hs
  refine ⟨a - z.1.toAdd, b - z.1.toAdd, _,
    hu.preimage (continuous_const.mul continuous_id), hu'.preimage_mul_left z.2, ?_⟩
  ext x
  change (z.1.toAdd + x.1.toAdd ∈ Ioo a b ∧ z.2 * x.2 ∈ u) ↔
    (x.1.toAdd ∈ Ioo _ _ ∧ z.2 * x.2 ∈ u)
  rw [mem_Ioo, mem_Ioo, sub_lt_iff_lt_add, lt_sub_iff_add_lt, add_comm]

theorem preimage_mul_right (hs : IsOpenRect s) (z : TimeGroup G) :
    IsOpenRect ((· * z) ⁻¹' s) := by
  obtain ⟨a, b, u, hu, hu', rfl⟩ := hs
  refine ⟨a - z.1.toAdd, b - z.1.toAdd, _,
    hu.preimage (continuous_id.mul continuous_const), hu'.preimage_mul_right z.2, ?_⟩
  ext x
  change (x.1.toAdd + z.1.toAdd ∈ Ioo a b ∧ x.2 * z.2 ∈ u) ↔
    (x.1.toAdd ∈ Ioo _ _ ∧ x.2 * z.2 ∈ u)
  rw [mem_Ioo, mem_Ioo, sub_lt_iff_lt_add, lt_sub_iff_add_lt]

theorem preimage_inv (hs : IsOpenRect s) : IsOpenRect (Inv.inv ⁻¹' s) := by
  obtain ⟨a, b, u, hu, hu', rfl⟩ := hs
  refine ⟨-b, -a, _, hu.preimage continuous_inv, hu'.preimage_inv, ?_⟩
  ext x
  change (-x.1.toAdd ∈ Ioo a b ∧ x.2⁻¹ ∈ u) ↔
    (x.1.toAdd ∈ Ioo _ _ ∧ x.2⁻¹ ∈ u)
  rw [mem_Ioo, mem_Ioo]
  apply and_congr _ Iff.rfl
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

end TimeGroup.IsOpenRect

end OAI.NumberTheory.Langlands
