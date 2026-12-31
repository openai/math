module

public import OAI.Analysis.Langlands.NormedFieldIsometries
import OAI.NumberTheory.Langlands.LocalFieldIntegers
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.AbsoluteValue.Equivalence

/-!
# Continuous maps of local fields

Since our norms extend standard absolute values, continuous ring homomorphisms
between local fields are automatically isometries, thus also finite.
-/

namespace OAI.NumberTheory.Langlands.RingHom
open _root_.RingHom

open Analysis.Langlands Langlands

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
    [LocalFld K] [LocalFld L] (f : K →+* L) (hf : Continuous f)
include hf

omit [LocalFld K] [LocalFld L] in
private theorem equiv_av :
    (NormedField.toAbsoluteValue K).IsEquiv
      ((NormedField.toAbsoluteValue L).comp f.injective) := by
  apply AbsoluteValue.isEquiv_of_lt_one_imp
  · obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := K)
    exact ⟨x, norm_pos_iff.mp (zero_lt_one.trans hx), hx.ne'⟩
  · intro x hx
    change ‖f x‖ < 1
    have ht := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr (show ‖x‖ < 1 from hx)
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    simpa only [Function.comp_def, map_zero, map_pow] using (hf.tendsto 0).comp ht

omit [LocalFld K] [LocalFld L] in
private theorem arch_test :
    (1 < ‖((2 : ℕ) : K)‖) ↔ (1 < ‖((2 : ℕ) : L)‖) := by
  rw [← map_natCast f]
  exact (equiv_av f hf).one_lt_iff

omit hf in
private theorem arch_iff_two (F : Type) [NontriviallyNormedField F] [LocalFld F] :
    IsArch F ↔ 1 < ‖((2 : ℕ) : F)‖ := by
  constructor
  · intro h
    rw [h.norm_nat]
    norm_num
  · intro h
    rcases LocalFld.dichotomy F with ha | hu
    · exact ha
    · exact (h.not_ge (IsUltrametricDist.norm_natCast_le_one F 2)).elim

public theorem isArch_iff : IsArch K ↔ IsArch L := by
  rw [arch_iff_two, arch_iff_two, arch_test f hf]

public theorem ultra_iff : IsUltrametricDist K ↔ IsUltrametricDist L := by
  have h (F : Type) [NontriviallyNormedField F] [LocalFld F] :
      IsUltrametricDist F ↔ ¬ IsArch F :=
    ⟨fun _ => not_isArch F, (LocalFld.dichotomy F).resolve_left⟩
  rw [h, h, f.isArch_iff hf]

private theorem exists_agree :
    ∃ x, 0 < ‖x‖ ∧ ‖x‖ ≠ 1 ∧ ‖f x‖ = ‖x‖ := by
  rcases LocalFld.dichotomy K with h | h
  · have := (f.isArch_iff hf).mp h
    refine ⟨((2 : ℕ) : K), ?_⟩
    rw [map_natCast, IsArch.norm_nat, IsArch.norm_nat]
    norm_num
  · have := (f.ultra_iff hf).mp h
    let p := resChar K
    have hp : ‖(p.val : K)‖ < 1 := (resChar_eq_iff K p).mp rfl
    have he : resChar L = p := (resChar_eq_iff L p).mpr (by
      rw [← map_natCast f]
      exact (equiv_av f hf).lt_one_iff.mp hp)
    have hp0 : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
    refine ⟨(p.val : K), ?_, hp.ne, ?_⟩
    · rw [show p = resChar K from rfl, norm_resChar]
      exact inv_pos.mpr hp0
    · rw [map_natCast]
      calc
        ‖(p.val : L)‖ = (p.val : ℝ)⁻¹ := he ▸ norm_resChar L
        _ = _ := (norm_resChar K).symm

public theorem isometry_of_continuous_local : Isometry f := by
  obtain ⟨c, -, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp (equiv_av f hf)
  have hr (x) : ‖x‖ ^ c = ‖f x‖ := congrFun hc x
  obtain ⟨x, hx, hx', hfx⟩ := exists_agree f hf
  have he : c = 1 := (Real.rpow_right_inj hx hx').mp (by rw [hr, Real.rpow_one, hfx])
  exact AddMonoidHomClass.isometry_of_norm f fun y => by rw [← hr, he, Real.rpow_one]

public theorem finite_of_continuous_local : f.Finite := by
  let := normedAlgebraOfIsometry f (f.isometry_of_continuous_local hf)
  exact LocalFld.finiteDimensional K L

end OAI.NumberTheory.Langlands.RingHom
