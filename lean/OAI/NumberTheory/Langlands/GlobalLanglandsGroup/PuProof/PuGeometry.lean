module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof.PuSteps
public import OAI.NumberTheory.Langlands.LocalLaws
public import OAI.NumberTheory.Langlands.FullLocalPicard.Picard
public import OAI.NumberTheory.Langlands.Param.FiniteLDefs
public import OAI.NumberTheory.Langlands.ParamFamily.EulerAPI
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.NumberTheory.Langlands.LocalChar.Finite
import OAI.NumberTheory.Langlands.LocalIndependence
import OAI.NumberTheory.Langlands.Param.EulerOps
import OAI.NumberTheory.Langlands.LocalChar.LocalCharFinite
import OAI.NumberTheory.Langlands.Inflate
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Square
import OAI.NumberTheory.Langlands.LocalEulerFactors

/-!
# Local ratios for geometric Euler data, and change by characters

Paper 6 pu:main. We realize the local quotient whose divisor we compare
against gamma. Twist it by local characters; relate this to global
twisting via FullLocalPicard.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof

open Langlands

open _root_.NumberField

open Langlands.Param

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {N : ℕ∞}

def qFinite {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
    (A : Param (W × SU2)) : MerUnits :=
  A.dual.L.reflect 1 / A.L

def qInfinite {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsArch L]
    (A : Param (LocalWeil L)) : MerUnits :=
  A.dual.archL.reflect 1 / A.archL

/-- Geometric line twist at a finite place. -/
def finiteLine {v : FinPlace F} (P : Prolong K ι v) (χ : LocalChar v.Comp) :
    Param (P.W × SU2) :=
  χ.toParam.comp (P.proj.comp (ContinuousMonoidHom.fst ..))

/-- Geometric ratio for local character twist. -/
def geo (X : URep.Class (ZF K ι)) :
    (v : Place F) → LocalChar v.Comp → MerUnits
  | .finite v, χ => qFinite (X.toParam.comp (Prolong.std K ι v).locFin * finiteLine _ χ)
  | .infinite v, χ => qInfinite (X.toParam.comp (Prolong.std K ι v).locInf * χ.toParam)

private def qDual (X : Param (ZF K ι)) (v : Place F) : MerUnits :=
  (X.dual.fullEuler.localFactor v).reflect 1 / X.fullEuler.localFactor v

lemma finiteLine_dual {v : FinPlace F} (P : Prolong K ι v) (χ : LocalChar v.Comp) :
    (finiteLine P χ).dual = finiteLine P χ⁻¹ := by
  rw [finiteLine, dual_comp, LocalChar.dual_toParam]; rfl

section line

variable (K ι) [HasPicard K]

def globalLine (χ : HeckeChar F) (hχ : χ.IsUnitary) : URep.Class (ZF K ι) :=
  .lineUnit (χ.comp (picardGeom K ι)) (fun _ ↦ hχ _)

variable {K ι} [FullLocalPicard K]

lemma picard_fin_geom {v : FinPlace F} (P : Prolong K ι v) (x) :
    picardGeom K ι (P.locFin x) = IdeleClass.single v (LocalWeil.classGeom _ (P.proj x.1)) := by
  rw [picardGeom_apply, FullLocalPicard.picard_fin, ← map_inv, LocalWeil.classGeom_apply]

lemma globalLine_fin {v : FinPlace F} (P : Prolong K ι v) (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    (globalLine K ι χ hχ).toParam.comp P.locFin =
      finiteLine P (χ.localComponent (.finite v)) := by
  ext x
  erw [globalLine, char_comp, URep.Class.char_toParam, URep.Class.char_lineUnit]
  change (χ (picardGeom K ι (P.locFin x)) : ℂ) = _
  rw [picard_fin_geom]
  rfl

lemma globalLine_inf {v : InfinitePlace F} (P : Prolong K ι v) (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    (globalLine K ι χ hχ).toParam.comp P.locInf =
      (χ.localComponent (.infinite v)).toParam := by
  ext x
  erw [globalLine, char_comp, URep.Class.char_toParam, URep.Class.char_lineUnit]
  change (χ (picardGeom K ι (P.locInf x)) : ℂ) = _
  rw [picardGeom_apply, FullLocalPicard.picard_inf, ← map_inv, ← LocalWeil.classGeom_apply]
  rfl

end line

variable [FullLocalLaws K]

lemma finiteLine_roots [LocalReciprocity]
    {v : FinPlace F} (P : Prolong K ι v) (χ : LocalChar v.Comp) :
    (finiteLine P χ).eulerRoots = χ.roots := by
  have e : finiteLine P χ = (χ.toParam.sp 0).comp (P.proj.prodMap (.id _)) := by
    rw [sp_zero]
    rfl
  rw [e, eulerRoots_comp_of_surjective _ _ P.compatible_proj P.proj_surjective,
    LocalChar.eulerRoots_sp_zero_toParam]

lemma euler_roots (X : URep.Class (ZF K ι)) {v : FinPlace F} (P : Prolong K ι v) :
    X.euler.roots v = (X.toParam.comp P.locFin).eulerRoots :=
  X.toParam.fullEuler_roots_eq P

private lemma qDual_fin (X : Param (ZF K ι)) {v : FinPlace F} (P : Prolong K ι v) :
    qDual X (.finite v) = qFinite (X.comp P.locFin) := by
  simp only [qDual, EulerData.localFactor_finite, EulerData.localFinite,
    fullEuler_roots_eq _ P, qFinite, dual_comp, L, P.q_eq]

private lemma qDual_inf (X : Param (ZF K ι)) {v : InfinitePlace F} (P : Prolong K ι v) :
    qDual X (.infinite v) = qInfinite (X.comp P.locInf) := by
  simp only [qDual, EulerData.localFactor_infinite, EulerData.localInfinite,
    fullEuler_arch_eq _ P, qInfinite, dual_comp, archL]

variable [ParamFamily.EulerTheory]

omit [FullLocalLaws K] in
private lemma ratio_eq (X : URep.Class (ZF K ι)) (v) :
    ratio X.euler v = qDual X.toParam v := by
  rw [qDual, X.toParam.fullEuler_dual X.unitary_toParam]
  rfl

variable (X : URep.Class (ZF K ι))

lemma ratio_fin {v : FinPlace F} (P : Prolong K ι v) :
    ratio X.euler (.finite v) = qFinite (X.toParam.comp P.locFin) := by
  rw [ratio_eq, qDual_fin _ P]

lemma geo_one (v) : geo X v 1 = ratio X.euler v := by
  rw [ratio_eq]
  cases v with
  | finite v =>
    rw [qDual_fin _ (.std ..), geo, finiteLine, LocalChar.toParam_one, comp_one, mul_one]
  | infinite v => rw [qDual_inf _ (.std ..), geo, LocalChar.toParam_one, mul_one]

lemma geo_hecke [HasPicard K] [FullLocalPicard K]
    (v) (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    geo X v (χ.localComponent v) = ratio (X * globalLine K ι χ hχ).euler v := by
  rw [ratio_eq, URep.Class.toParam_mul]
  cases v with
  | finite v => rw [qDual_fin _ (.std ..), geo, comp_mul, globalLine_fin]
  | infinite v => rw [qDual_inf _ (.std ..), geo, comp_mul, globalLine_inf]

omit [ParamFamily.EulerTheory] in
private lemma translate_local (D : EulerData F) (v) (z) :
    (D.translate z).localFactor v = (D.localFactor v).translate z := by
  cases v with
  | finite _ => exact D.localFinite_translate ..
  | infinite _ => exact D.localInfinite_translate ..

private lemma qDual_twist (X : Param (ZF K ι)) (v) (z) :
    qDual (X.twist z) v = (qDual X v).translate z := by
  rw [qDual, dual_twist, fullEuler_twist, fullEuler_twist, translate_local, translate_local,
    qDual, map_div, MerUnits.reflect_translate, MerUnits.translate_reflect, sub_eq_add_neg]

lemma geo_shift [LocalReciprocity] (v) (z : ℂ) :
    geo X v (.normPow _ z) = (geo X v 1).translate z := by
  rw [geo_one, ratio_eq, ← qDual_twist]
  cases v with
  | finite v =>
    let P := Prolong.std K ι v
    rw [qDual_fin _ P, geo]
    apply congrArg
    ext x
    rw [char_mul, Pi.mul_apply, char_comp, char_comp, char_twist, mul_comm,
      finiteLine, char_comp, LocalChar.char_toParam, LocalChar.coe_normPow,
      LocalReciprocity.modulus_classGeom, Real.log_exp]
    exact congrArg (fun t : Multiplicative ℝ ↦ Complex.exp (z * t.toAdd) * _)
      (P.time_locFin x).symm
  | infinite v =>
    let P := Prolong.std K ι v
    rw [qDual_inf _ P, geo]
    apply congrArg
    ext x
    rw [char_mul, Pi.mul_apply, char_comp, char_comp, char_twist, mul_comm,
      LocalChar.char_toParam, LocalChar.coe_normPow,
      LocalReciprocity.modulus_classGeom, Real.log_exp]
    exact congrArg (fun t : Multiplicative ℝ ↦ Complex.exp (z * t.toAdd) * _)
      (P.time_locInf x).symm

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PuProof
