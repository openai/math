module

public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.NumberTheory.Langlands.UnitFiltration
public import OAI.NumberTheory.Langlands.AbsGal.Abs

/-!
# Ramification under local reciprocity
-/

public section

open OAI.GroupTheory.Langlands

namespace OAI.NumberTheory.Langlands

/-- Upper numbering corresponds to unit filtration under local reciprocity. -/
class LocalRamificationLaw : Prop where
  artLocal_upper (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      (r : ℝ) :
    (unitFiltration K ⌈r⌉₊).map (artLocal K).toMonoidHom =
      (AbsGal.upper K r).map (TopAb.mk _).toMonoidHom

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.LocalRamificationLaw

open Topology LocalWeil LocalReciprocity

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private theorem lift_upper [LocalReciprocity] {H : Subgroup Kˣ}
    {J : Subgroup (AbsGal K)}
    (h : H.map (artLocal K).toMonoidHom = J.map (TopAb.mk _).toMonoidHom) :
    (J.comap (toGalois K).toMonoidHom).map (classArith K).toMonoidHom = H := by
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    have : artLocal K (classArith K w) ∈ H.map (artLocal K).toMonoidHom :=
      h ▸ ⟨_, hw, (artLocal_classArith K w).symm⟩
    obtain ⟨a, ha, e⟩ := this
    rwa [injective_artLocal K e] at ha
  · intro a ha
    obtain ⟨σ, hσ, e⟩ := h.le (Subgroup.mem_map_of_mem _ ha)
    obtain ⟨w, rfl, rfl⟩ := exists_weil K a σ e.symm
    exact ⟨w, hσ, rfl⟩

omit [IsUltrametricDist K] in
private theorem map_geom (J : Subgroup (LocalWeil K)) :
    J.map (classGeom K).toMonoidHom = J.map (classArith K).toMonoidHom := by
  apply le_antisymm <;> rintro _ ⟨w, hw, rfl⟩ <;> refine ⟨_, J.inv_mem hw, ?_⟩
  · change classArith K w⁻¹ = classGeom K w
    rw [classGeom_apply, map_inv]
  · change classGeom K w⁻¹ = classArith K w
    rw [map_inv, classGeom_apply, inv_inv]

variable [LocalRamificationLaw]

theorem artLocal_upperPlus {r : ℝ} (hr : 0 ≤ r) :
    (unitFiltration K (⌊r⌋₊ + 1)).map (artLocal K).toMonoidHom =
      (AbsGal.upperPlus K r).map (TopAb.mk _).toMonoidHom := by
  apply le_antisymm
  · conv_lhs => rw [← Nat.ceil_natCast (R := ℝ) (⌊r⌋₊ + 1), artLocal_upper]
    exact Subgroup.map_mono (AbsGal.upper_le_upperPlus K (by
      push_cast; exact Nat.lt_floor_add_one r))
  · rw [Subgroup.map_le_iff_le_comap]
    refine AbsGal.upperPlus_le K ?_ fun s h => ?_
    · exact ((isCompact_unitFiltration K _).image
        (artLocal K).continuous).isClosed.preimage (TopAb.mk _).continuous
    · rw [← Subgroup.map_le_iff_le_comap, ← artLocal_upper]
      exact Subgroup.map_mono (unitFiltration_antitone K (Nat.succ_le_of_lt
        (Nat.lt_ceil.mpr ((Nat.floor_le hr).trans_lt h))))

variable [LocalReciprocity]

theorem classArith_upper (r : ℝ) :
    ((AbsGal.upper K r).comap (toGalois K).toMonoidHom).map (classArith K).toMonoidHom =
      unitFiltration K ⌈r⌉₊ :=
  lift_upper K (artLocal_upper K r)

theorem classGeom_upper (r : ℝ) :
    ((AbsGal.upper K r).comap (toGalois K).toMonoidHom).map (classGeom K).toMonoidHom =
      unitFiltration K ⌈r⌉₊ := by
  rw [map_geom, classArith_upper K r]

theorem mem_iff_classArith_upper (r : ℝ) (a : Kˣ) :
    a ∈ unitFiltration K ⌈r⌉₊ ↔
      ∃ w, toGalois K w ∈ AbsGal.upper K r ∧ classArith K w = a := by
  rw [← classArith_upper K r]
  rfl

theorem mem_iff_classGeom_upper (r : ℝ) (a : Kˣ) :
    a ∈ unitFiltration K ⌈r⌉₊ ↔
      ∃ w, toGalois K w ∈ AbsGal.upper K r ∧ classGeom K w = a := by
  rw [← classGeom_upper K r]
  rfl

theorem classArith_upperPlus {r : ℝ} (hr : 0 ≤ r) :
    ((AbsGal.upperPlus K r).comap (toGalois K).toMonoidHom).map (classArith K).toMonoidHom =
      unitFiltration K (⌊r⌋₊ + 1) :=
  lift_upper K (artLocal_upperPlus K hr)

theorem classGeom_upperPlus {r : ℝ} (hr : 0 ≤ r) :
    ((AbsGal.upperPlus K r).comap (toGalois K).toMonoidHom).map (classGeom K).toMonoidHom =
      unitFiltration K (⌊r⌋₊ + 1) := by
  rw [map_geom, classArith_upperPlus K hr]

theorem mem_iff_classArith_upperPlus {r : ℝ} (hr : 0 ≤ r) (a : Kˣ) :
    a ∈ unitFiltration K (⌊r⌋₊ + 1) ↔
      ∃ w, toGalois K w ∈ AbsGal.upperPlus K r ∧ classArith K w = a := by
  rw [← classArith_upperPlus K hr]
  rfl

theorem mem_iff_classGeom_upperPlus {r : ℝ} (hr : 0 ≤ r) (a : Kˣ) :
    a ∈ unitFiltration K (⌊r⌋₊ + 1) ↔
      ∃ w, toGalois K w ∈ AbsGal.upperPlus K r ∧ classGeom K w = a := by
  rw [← classGeom_upperPlus K hr]
  rfl

end OAI.NumberTheory.Langlands.LocalRamificationLaw
