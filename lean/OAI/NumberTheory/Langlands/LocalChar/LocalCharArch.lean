module

public import OAI.NumberTheory.Langlands.LocalChar
public import OAI.NumberTheory.Langlands.LocalChar.Arch
public import OAI.NumberTheory.Langlands.Param.ArchLinesDefs
public import OAI.NumberTheory.Langlands.LocalWeil.ArchTime
public import OAI.NumberTheory.Langlands.ParamTwist
import OAI.NumberTheory.Langlands.ArchFactors
import OAI.NumberTheory.Langlands.LocalWeil.ClassArch

/-!
# Parameter of an archimedean character
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open ArchBlock

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] (χ : LocalChar K)

/-- Archimedean block for a character. -/
def archBlock : ArchBlock :=
  if absDegree K = 1 then real (if χ.weight = 0 then 0 else 1) χ.param
  else complex χ.weight χ.param

@[elab_as_elim] theorem arch_cases {motive : LocalChar K → Prop}
    (χ : LocalChar K) (h : ∀ m s, motive (arch K m s)) : motive χ := by
  rw [← arch_weight_param χ]
  apply h

@[elab_as_elim] theorem real_cases (hr : absDegree K = 1) {motive : LocalChar K → Prop}
    (χ : LocalChar K) (h : ∀ (e : Fin 2) (s : ℂ), motive (arch K e.val s)) : motive χ := by
  rw [← arch_weight_param χ]
  rcases weight_of_real χ hr with h' | h' <;> rw [h']
  · exact h 0 _
  · exact h 1 _

theorem weight_arch_fin (e : Fin 2) (s : ℂ) :
    (arch K e.val s).weight = e.val := by
  apply weight_arch_of
  intro _
  omega

theorem archBlock_real (hr : absDegree K = 1) (e : Fin 2) (s : ℂ) :
    (arch K e.val s).archBlock = real e s := by
  rw [archBlock, ite_eq_left hr, weight_arch_fin, param_arch]
  fin_cases e <;> rfl

theorem archBlock_complex (hc : absDegree K = 2) (m : ℤ) (s : ℂ) :
    (arch K m s).archBlock = complex m s := by
  simp [archBlock, hc, weight_arch]

@[simp] theorem degree_archBlock : χ.archBlock.degree = absDegree K := by
  rcases absDegree_arch K with h | h <;> simp [archBlock, h, degree]

@[simp] theorem dim_archBlock : χ.archBlock.dim = 1 := by unfold archBlock; split <;> rfl

@[simp] theorem exponent_archBlock : χ.archBlock.exponent = χ.param := by
  unfold archBlock; split <;> rfl

@[simp] theorem lines_archBlock : χ.archBlock.lines K = [χ] := by
  rcases absDegree_arch K with hr | hc
  · refine real_cases hr χ ?_
    intro e s
    rw [archBlock_real hr]
    rfl
  · refine arch_cases χ ?_
    intro m s
    rw [archBlock_complex hc]
    rfl

@[simp] theorem shifts_archBlock : χ.archBlock.shifts = χ.shifts := by
  rcases absDegree_arch K with hr | hc
  · refine real_cases hr χ ?_
    intro e s
    rw [archBlock_real hr, shifts, ite_eq_left hr, shift, weight_arch_fin, hr, param_arch]
    simp [ArchBlock.shifts]
  · simp [shifts, shift, hc, archBlock, ArchBlock.shifts]

@[simp] theorem iPow_archBlock : χ.archBlock.iPow = χ.weight.natAbs := by
  rcases absDegree_arch K with hr | hc
  · refine real_cases hr χ ?_
    intro e s
    rw [archBlock_real hr, weight_arch_fin]
    rfl
  · simp [archBlock, hc, iPow]

end OAI.NumberTheory.Langlands.LocalChar

namespace OAI.NumberTheory.Langlands.LocalChar

open ArchBlock LocalWeil Param

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] (χ : LocalChar K)

theorem toParam_complex (hc : absDegree K = 2) (m : ℤ) (s : ℂ) :
    (arch K m s).toParam = (complex m s).param K := by
  apply (matches_iff_eq (b := complex m s) hc.symm).mp
  rw [matches_complex_iff hc]
  ext z
  rw [char_weightParam]
  change (arch K m s (classGeom K (ofComplex K z)) : ℂ) = _
  rw [coe_arch, coe_modulus, hc,
    ← norm_archEmb (classGeom K (ofComplex K z) : K), archEmb_classGeom_complex hc]
  simp [weightChar, Real.log_pow]

theorem arch_classGeom_ofComplex_real (hr : absDegree K = 1) (m : ℤ) (s : ℂ) (z : ℂˣ) :
    (arch K m s (classGeom K (ofComplex K z)) : ℂ) = weightChar (0, s) z := by
  rw [coe_arch, coe_modulus, hr,
    ← norm_archEmb (classGeom K (ofComplex K z) : K), archEmb_classGeom_real hr,
    Complex.normSq_eq_norm_sq]
  simp [weightChar, Real.log_pow]

theorem arch_classGeom_j_real (hr : absDegree K = 1) (m : ℤ) (s : ℂ) :
    (arch K m s (classGeom K (j K)) : ℂ) = (-1 : ℂ)^m := by
  rw [classGeom_j hr, arch_neg_one]

theorem toParam_real (hr : absDegree K = 1) (e : Fin 2) (s : ℂ) :
    (arch K e.val s).toParam = (real e s).param K := by
  have h (z : ℂˣ) :
      (arch K e.val s (classGeom K (ofComplex K z)) : ℂ) = (real e s).complexChar z := by
    rw [arch_classGeom_ofComplex_real hr]
    simp [complexChar, ArchBlock.weights]
  apply (matches_iff_eq (b := real e s) hr.symm).mp
  refine ⟨fun z => h z, fun z => ?_⟩
  rw [char_toParam, map_mul, map_mul, Units.val_mul, h, classGeom_j hr,
    arch_neg_one, zpow_natCast]
  rfl

theorem toParam_arch : χ.toParam = χ.archBlock.param K := by
  rcases absDegree_arch K with hr | hc
  · refine real_cases hr χ ?_
    intro e s
    rw [toParam_real hr, archBlock_real hr]
  · refine arch_cases χ ?_
    intro m s
    rw [toParam_complex hc, archBlock_complex hc]

@[simp] theorem archBlocks_toParam : χ.toParam.archBlocks = {χ.archBlock} := by
  rw [toParam_arch, archBlocks_param χ.degree_archBlock]

@[simp] theorem shifts_toParam : χ.toParam.shifts = χ.shifts := by simp [Param.shifts]

@[simp] theorem archEps_toParam :
    χ.toParam.archEps = Units.mk0 Complex.I Complex.I_ne_zero ^ χ.weight.natAbs := by
  simp [Param.archEps, eps]

@[simp] theorem archLines_toParam : χ.toParam.archLines = {χ} := by simp [archLines]

theorem toParam_normPow_arch (s : ℂ) :
    (normPow K s).toParam = (1 : Param (LocalWeil K)).twist s := by
  rw [← arch_zero]
  rcases absDegree_arch K with hr | hc
  · exact (toParam_real hr 0 s).trans (ArchBlock.param_radial hr s)
  · rw [toParam_complex hc, param_radial_complex hc]

end OAI.NumberTheory.Langlands.LocalChar
