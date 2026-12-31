module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs
public import OAI.NumberTheory.Langlands.HeckeChar.GlobalExponent
public import OAI.NumberTheory.Langlands.UnitaryDualUnit
public import OAI.NumberTheory.Langlands.URep.Class.TimeGroupTimeMult
import OAI.NumberTheory.Langlands.TimeMultLemmas
import OAI.NumberTheory.Langlands.URep.Class.Terms
import OAI.NumberTheory.Langlands.UOpsDual

/-!
# The pullback of a Hecke character, and its pure-time constituent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open Analysis.Langlands Langlands

open Langlands.GlobalLanglandsGroup Complex
open scoped Classical

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
    {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) (χ : HeckeChar F)

def pic (z : ZF K ι) : ℂ := χ (picard K ι z)

def picHom : ZF K ι →ₜ* ℂ where
  toFun := χ.pic K ι
  map_one' := by simp [pic]
  map_mul' := by intros; simp [pic]
  continuous_toFun := by unfold pic; fun_prop

lemma pic_mul (z w : ZF K ι) :
    χ.pic K ι (z * w) = χ.pic K ι z * χ.pic K ι w :=
  map_mul (picHom K ι χ) z w

variable (hχ : χ.IsUnitary)

def picX : UDual (ZF K ι) :=
  UDual.line (χ.picHom K ι) (fun _ => hχ _)

theorem picX_char (z) : (χ.picX K ι hχ).char z = χ.pic K ι z :=
  UDual.char_line ..

variable [Picard K]

lemma pic_normPow (t : ℝ) (z : ZF K ι) :
    (normPow F (I*t)).pic K ι z = timeChar (-t) z.1 := by
  rw [pic, coe_normPow, ← Picard.time ι, timeChar_apply, IdeleClass.time_apply,
    negLogEquiv_apply, toAdd_ofAdd]
  congr 1
  push_cast
  ring

def pure (χ : HeckeChar F) (t : ℝ) : ℕ :=
  if χ = normPow F (I*t) then 1 else 0

lemma pic_timeMult :
    (χ.picX K ι hχ).val.dual.timeMult = pure χ := by
  funext t
  rw [URep.Class.timeMult_dual, URep.Class.timeMult_eq, TimeMode.irred_time,
    URep.Class.mult_val, pure]
  congr 1
  apply propext
  constructor
  · intro h
    ext x
    obtain ⟨z, rfl⟩ := Picard.surjective (K := K) ι x
    change χ.pic K ι z = (normPow F (I*t)).pic K ι z
    erw [pic_normPow, ← picX_char K ι χ hχ, h, UDual.char_line]
    rfl
  · rintro rfl
    unfold picX
    congr 1
    ext z
    exact pic_normPow ..

end OAI.NumberTheory.Langlands.HeckeChar
