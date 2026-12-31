module

public import OAI.NumberTheory.Langlands.LocalChar
public import OAI.NumberTheory.Langlands.LocalChar.Conductor
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
public import OAI.NumberTheory.Langlands.Param.FiniteArtinDefs
import OAI.NumberTheory.Langlands.Param.Artin
import OAI.NumberTheory.Langlands.ParamRestriction

/-!
# The Artin conductor of a local character

Apply with `h := LocalRamificationLaw.classGeom_upper K` under local reciprocity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Param LocalWeil UpperRam MeasureTheory Set

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (χ : LocalChar K)
  (h : ∀ r, (ram r).map (classGeom K).toMonoidHom = unitFiltration K ⌈r⌉₊)

include h

theorem trivialOn_toParam_ram (r : ℝ) :
    χ.toParam.TrivialOn (ram r) ↔ χ.conductor ≤ ⌈r⌉₊ := by
  rw [conductor_le, ← h, Subgroup.map_le_iff_le_comap, trivialOn_iff_char]
  simp only [char_toParam, dim_toParam, Nat.cast_one, Units.val_eq_one]
  rfl

theorem ramCodim_toParam (r : ℝ) :
    χ.toParam.rep.ramCodim r = if ⌈r⌉₊ < χ.conductor then 1 else 0 := by
  rw [FRep.ramCodim, dim_rep, fixedDim_rep, dim_toParam]
  split
  next hh =>
    have hd : χ.toParam.fixedDim (ram r) < χ.toParam.dim := by
      rw [lt_iff_le_and_ne, Ne, fixedDim_eq_dim, trivialOn_toParam_ram _ h]
      exact ⟨fixedDim_le .., not_le_of_gt hh⟩
    rw [dim_toParam, Nat.lt_one_iff] at hd
    simp [hd]
  next hh =>
    have he := (trivialOn_toParam_ram χ h r).mpr (not_lt.mp hh)
    rw [← fixedDim_eq_dim, dim_toParam] at he
    rw [he, sub_self]

theorem swan_toParam :
    χ.toParam.swan = ((χ.conductor - 1 : ℕ) : ℝ) := by
  simp only [swan, FRep.swan, ramCodim_toParam χ h]
  cases χ.conductor with
  | zero => simp
  | succ n =>
    simp only [Nat.lt_succ_iff, Nat.ceil_le, Nat.add_sub_cancel]
    change ∫ r in Ioi (0 : ℝ), (Iic (n : ℝ)).indicator (fun _ => (1 : ℝ)) r = _
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, setIntegral_const]
    simp

theorem artin_sp_zero_toParam : (χ.toParam.sp 0).artin = χ.conductor := by
  rw [artin_sp_zero, swan_toParam χ h]
  have hc := ramCodim_toParam χ h 0
  rw [FRep.ramCodim, dim_rep, fixedDim_rep, ram_zero, Nat.ceil_zero] at hc
  rw [hc]
  cases χ.conductor <;> simp [add_comm]

end OAI.NumberTheory.Langlands.LocalChar
