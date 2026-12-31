module

public import OAI.NumberTheory.Langlands.HeckeChar.HeckeComparison
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.NumberTheory.Langlands.LocalWeil.UpperRam
import OAI.NumberTheory.Langlands.LocalChar.LocalCharArtin
import OAI.NumberTheory.Langlands.LocalChar.LocalCharFinite
import OAI.NumberTheory.Langlands.LocalChar.LocalCharArch
import OAI.NumberTheory.Langlands.LocalRam
import OAI.NumberTheory.Langlands.Inflate
import OAI.NumberTheory.Langlands.SU2.Classification
import OAI.NumberTheory.Langlands.UOpsOps

/-!
# Hecke comparison via local reciprocity (including its ramification theorem)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open Langlands

open Langlands.GlobalLanglandsGroup _root_.NumberField Langlands.LocalWeil

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
    [Stabilizers K] [FullLocal K]
    {F : Type} [Field F] [NumberField F]
    {ι : ClosureHom ℚ F} (χ : HeckeChar F) (hχ : χ.IsUnitary)
    [FullLocalPicard K]

private theorem fin {v : FinPlace F} (P : Prolong K ι v) :
    (χ.picE K ι hχ).toParam.comp P.locFin =
      ((χ.localComponent v).toParam.sp 0).comp (P.proj.prodMap (.id _)) := by
  apply Param.ext
  funext z
  rw [Param.char_comp, Param.char_comp, URep.Class.char_toParam,
    picE, URep.Class.char_dual]
  change (χ.picX ..).char _ = _
  rw [picX_char, pic, map_inv, FullLocalPicard.picard_fin, Param.char_sp]
  simp [localComponent_apply, classGeom_apply]

private theorem arch {v : InfinitePlace F} (P : Prolong K ι v) :
    ((χ.picE K ι hχ).toParam.comp P.locInf).shifts = (χ.localComponent v.toPlace).shifts := by
  rw [← LocalChar.shifts_toParam]
  congr 1
  apply Param.ext
  funext z
  rw [Param.char_comp, URep.Class.char_toParam, picE, URep.Class.char_dual]
  change (χ.picX ..).char _ = _
  rw [picX_char, pic, map_inv, FullLocalPicard.picard_inf]
  simp [localComponent_apply, classGeom_apply]

variable [FullLocalBasic K] [FullLocalRam K] [LocalReciprocity]

omit [FullLocalRam K] in
private theorem roots {v : FinPlace F} (P : Prolong K ι v) :
    ((χ.picE K ι hχ).toParam.comp P.locFin).eulerRoots = (χ.localComponent v).roots := by
  rw [fin, Param.eulerRoots_comp_of_surjective _ _ P.compatible_proj P.proj_surjective,
    LocalChar.eulerRoots_sp_zero_toParam]

variable (h : ∀ (v : FinPlace F) (r : ℝ),
  (UpperRam.ram r).map (classGeom v.Comp).toMonoidHom = unitFiltration v.Comp ⌈r⌉₊)
include h

omit [LocalReciprocity] in
private theorem conductor {v : FinPlace F} (P : Prolong K ι v) :
    ((χ.picE K ι hχ).toParam.comp P.locFin).artin = (χ.localComponent v).conductor := by
  rw [fin, Param.artin_comp_of_surjective _ _ P.compatible_proj P.proj_surjective P.map_ram_proj,
    LocalChar.artin_sp_zero_toParam _ (h v)]

set_option backward.isDefEq.respectTransparency.types false in
variable (K ι) in
theorem comparison : Comparison K ι χ hχ where
  roots := roots χ hχ
  conductor := conductor χ hχ h
  arch := arch χ hχ
  euler := by
    apply EulerData.ext
    · exact funext fun _ => roots χ hχ _
    · exact funext fun _ => arch χ hχ _
    · apply Real.log_injOn_pos (EulerData.conductor_pos _) (EulerData.conductor_pos _)
      have hd : (χ.picE K ι hχ).toParam.dim = 1 := by simp [picE, picX]
      rw [URep.Class.euler, Param.fullEuler_log_conductor, hd, Nat.cast_one, one_mul,
        euler_conductor, Real.log_mul _ (Nat.cast_pos.mpr χ.conductorNorm_pos).ne',
        conductorNorm, Nat.cast_finprod', Real.log_finprod]
      · congr 1
        apply finsum_congr
        intro v
        rw [conductor χ hχ h, Nat.cast_pow, Real.log_pow]
        rfl
      · intro v
        exact Nat.cast_pos.mpr (pow_pos v.q_pos _)
      · exact abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))

end OAI.NumberTheory.Langlands.HeckeChar
