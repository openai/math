module

public import OAI.NumberTheory.Langlands.LocalChar.Unramified
public import OAI.NumberTheory.Langlands.UnitFiltration
import OAI.NumberTheory.Langlands.ContinuousMonoidHom.Small

/-!
# Conductor of a local multiplicative character
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (χ η : LocalChar K)

open Classical

private theorem exists_level : ∃ n, unitFiltration K n ≤ χ.ker := by
  obtain ⟨U, hU, h⟩ := χ.exists_small
  obtain ⟨n, -, hn⟩ := (nhds_basis_unitFiltration K).mem_iff.mp hU
  exact ⟨n, h _ hn⟩

/-- Least level where the character is trivial on the unit filtration. -/
def conductor : ℕ := Nat.find (exists_level χ)

theorem unitFiltration_conductor_le_ker : unitFiltration K χ.conductor ≤ χ.ker :=
  Nat.find_spec (exists_level χ)

theorem conductor_le {n : ℕ} : χ.conductor ≤ n ↔ unitFiltration K n ≤ χ.ker :=
  ⟨fun h ↦ (unitFiltration_antitone K h).trans χ.unitFiltration_conductor_le_ker,
    Nat.find_min' (exists_level χ)⟩

theorem conductor_eq_zero : χ.conductor = 0 ↔ χ.Unramified := by
  rw [← nonpos_iff_eq_zero, conductor_le]
  exact ⟨fun h _ hx ↦ h (mem_unitFiltration_zero.mpr hx),
    fun h _ hx ↦ h _ (mem_unitFiltration_zero.mp hx)⟩

@[simp] theorem conductor_one : conductor (K := K) 1 = 0 :=
  (conductor_eq_zero _).mpr unramified_one

theorem isOpen_ker : IsOpen (χ.ker : Set Kˣ) :=
  Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset
    (unitFiltration_mem_nhds K χ.conductor) χ.unitFiltration_conductor_le_ker)

@[simp] theorem conductor_inv : χ⁻¹.conductor = χ.conductor := by
  apply le_antisymm <;> rw [conductor_le]
  · intro x hx
    have h : χ x = 1 := χ.unitFiltration_conductor_le_ker hx
    change (χ x)⁻¹ = 1
    rw [h, inv_one]
  · intro x hx
    have h : (χ x)⁻¹ = 1 := χ⁻¹.unitFiltration_conductor_le_ker hx
    exact inv_eq_one.mp h

theorem conductor_mul_le : (χ * η).conductor ≤ max χ.conductor η.conductor := by
  rw [conductor_le]
  intro x hx
  have hχ : χ x = 1 := (χ.conductor_le).mp (le_max_left _ _) hx
  have hη : η x = 1 := (η.conductor_le).mp (le_max_right _ _) hx
  change χ x * η x = 1
  rw [hχ, hη, mul_one]

theorem conductor_mul_of_lt (h : χ.conductor < η.conductor) :
    (χ * η).conductor = η.conductor := by
  have h₁ := conductor_mul_le χ η
  have h₂ := conductor_mul_le χ⁻¹ (χ * η)
  rw [inv_mul_cancel_left, conductor_inv] at h₂
  omega

theorem conductor_mul_of_gt (h : η.conductor < χ.conductor) :
    (χ * η).conductor = χ.conductor := by rw [mul_comm, conductor_mul_of_lt _ _ h]

theorem conductor_mul_of_unramified {η : LocalChar K} (h : η.Unramified) :
    (χ * η).conductor = χ.conductor := by
  by_cases g : χ.Unramified
  · rw [((χ * η).conductor_eq_zero).mpr (g.mul h), (χ.conductor_eq_zero).mpr g]
  · apply conductor_mul_of_gt
    rw [(η.conductor_eq_zero).mpr h]
    exact Nat.pos_of_ne_zero ((χ.conductor_eq_zero).not.mpr g)

@[simp] theorem conductor_normPow (s : ℂ) : (normPow K s).conductor = 0 :=
  (conductor_eq_zero _).mpr (unramified_normPow _)

@[simp] theorem conductor_mul_normPow (s : ℂ) :
    (χ * normPow K s).conductor = χ.conductor :=
  conductor_mul_of_unramified _ (unramified_normPow _)

open Topology in
theorem eventually_eq (x : Kˣ) : ∀ᶠ y in 𝓝 x, χ y = χ x := by
  have hx : x / x ∈ χ.ker := by simp
  filter_upwards [(continuous_id'.div' (continuous_const (y := x))).continuousAt
    (χ.isOpen_ker.mem_nhds hx)] with y hy
  rw [← div_eq_one, ← map_div]
  exact hy

end OAI.NumberTheory.Langlands.LocalChar
