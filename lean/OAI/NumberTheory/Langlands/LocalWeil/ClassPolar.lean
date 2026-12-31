module

public import OAI.NumberTheory.Langlands.LocalWeil.Weil
public import OAI.NumberTheory.Langlands.LocalWeil.Class
public import OAI.NumberTheory.Langlands.MulHaarArch
import OAI.NumberTheory.Langlands.LocalWeil.ClassArch

/-!
# Local archimedean class map on sheets
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace LocalWeil

open _root_.MeasureTheory Set TimeGroup ArithmeticGeometry.Langlands.ArchKernel Function
open scoped ENNReal

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

lemma classArith_sheet_complex (h : absDegree K = 2) (z : TimeGroup Circle) :
    archEmb K (classArith K (sheet K z)) = (polar z : ℂ)⁻¹ := by
  rw [sheet_apply,archEmb_classArith_complex h]

lemma classArith_sheet_real (h : absDegree K = 1) (z : TimeGroup Circle) :
    classArith K (sheet K z) = localScale K z.1 := by
  apply Units.ext
  apply (archEmb K).injective
  rw [sheet_apply,archEmb_classArith_real h,localScale_val,archEmb_realHom,h,
    Complex.normSq_eq_norm_sq,norm_polar, pow_two,← Real.exp_add,add_halves]
  simp [Complex.exp_neg]


lemma classArith_sheetJ (h : absDegree K = 1) (z : TimeGroup Circle) :
    classArith K (sheetJ K z) = -localScale K z.1 := by
  rw [sheetJ,map_mul,classArith_sheet_real h,classArith_j h]
  simp

omit [IsArch K] in
lemma localTime_neg_unit (a : Kˣ) :
    localTime K (-a) = localTime K a := by
  apply Multiplicative.toAdd.injective
  rw [localTime_norm,localTime_norm,Units.val_neg,norm_neg]

lemma localTime_classArith_arch (w : LocalWeil K) :
    localTime K (classArith K w) = ntime K w := by
  induction w using arch_cases with
  | pos z =>
    obtain ⟨z,rfl⟩ := polar.surjective z
    rw [← sheet_apply,ntime_sheet]
    rcases absDegree_arch K with h|h
    · rw [classArith_sheet_real h, localTime_localScale]
    apply Multiplicative.toAdd.injective
    rw [localTime_norm, ← norm_archEmb,classArith_sheet_complex h,norm_inv,
      Real.log_inv,h, mul_neg, neg_neg, Nat.cast_ofNat,time_polar]
  | neg h z =>
    obtain ⟨z,rfl⟩ := polar.surjective z
    rw [← sheet_apply,← sheetJ,ntime_sheetJ,classArith_sheetJ h,localTime_neg_unit,localTime_localScale]

lemma eq_localScale_or_neg (h : absDegree K = 1) (a : Kˣ) :
    a = localScale K (localTime K a) ∨ a = -localScale K (localTime K a) := by
  obtain ⟨x,hx⟩ := surjective_realHom h a
  have : (localScale K (localTime K a) : K) = realHom K |x| := by
    rw [localScale_val,← norm_of_localTime,← hx,
      (isometry_realHom K).norm_map_of_map_zero (map_zero _),Real.norm_eq_abs]
  rcases abs_choice x with he|he
  · exact .inl (Units.ext (by rw [this,he,hx]))
  · exact .inr (Units.ext (by rw [Units.val_neg,this,he,map_neg,hx,neg_neg]))

lemma classArith_sheet_bijective (h : absDegree K = 2) :
    Bijective (classArith K ∘ sheet K) := by
  constructor
  · intro x y e
    have : (polar x : ℂ)⁻¹ = (polar y : ℂ)⁻¹ := by
      simp only [Function.comp_apply] at e
      rw [← classArith_sheet_complex h,← classArith_sheet_complex h,e]
    exact polar.injective (Units.ext (inv_injective this))
  · intro a
    let u := Units.map (archEmb K).toMonoidHom a
    obtain ⟨z,hz⟩ := polar.surjective (u⁻¹)
    refine ⟨z,Units.ext ((archEmb K).injective ?_)⟩
    rw [Function.comp_apply,classArith_sheet_complex h,hz,Units.val_inv_eq_inv_val,inv_inv]
    rfl

lemma arch_classArith_surjective : Surjective (classArith K) := by
  rcases absDegree_arch K with h|h
  · intro a
    rcases eq_localScale_or_neg h a with he|he
    · exact ⟨_,(classArith_sheet_real h (localTime K a,1)).trans he.symm⟩
    · exact ⟨_,(classArith_sheetJ h (localTime K a,1)).trans he.symm⟩
  exact Surjective.of_comp (classArith_sheet_bijective h).2

end OAI.NumberTheory.Langlands.LocalWeil
