module

public import OAI.NumberTheory.Langlands.AdeleMap
public import OAI.NumberTheory.Langlands.ContinuousRingEquiv.MatrixGroupContinuousRingEquiv
public import OAI.NumberTheory.Langlands.MGL.Split
import OAI.NumberTheory.Langlands.ProductFormula

/-! Adelic transport under a field isomorphism. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport

open Langlands

open _root_.NumberField

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]


variable (e : F ≃+* E) {n : ℕ}

@[expose] def ad : ContinuousRingEquiv (Adele F) (Adele E) where
  toFun := Adele.map e
  invFun := Adele.map e.symm
  left_inv x := by rw [← Adele.map_comp]; simp
  right_inv x := by rw [← Adele.map_comp]; simp
  map_mul' := map_mul _
  map_add' := map_add _
  continuous_toFun := Adele.continuous_map _
  continuous_invFun := Adele.continuous_map _

theorem ad_apply (x) : ad e x = Adele.map e x := rfl

theorem rat (g : MGL n F) : (ad e).mgl (MGL.rat g) = MGL.rat (MGL.map e g) :=
  Matrix.GeneralLinearGroup.ext fun i j => Adele.map_algebraMap (e : F →+* E) (g.val i j)

open scoped NNReal

private theorem archScalar (x : ℝ≥0ˣ) :
    Idele.map e (Idele.archScalar F x) = Idele.archScalar E x := by
  apply DFunLike.ext
  rintro (w|w)
  · let v := w.restrict (e : F →+* E)
    have h : w.toPlace.restrict e = v.toPlace := rfl
    rw [Idele.map_apply _ h,
      Idele.archScalar_finite, map_one, Idele.archScalar_finite]
  · let v := w.comap (e : F →+* E)
    have h : w.toPlace.restrict e = v.toPlace := rfl
    rw [Idele.map_apply _ h, Idele.archScalar_infinite, Idele.archScalar_infinite]
    apply Units.ext
    rw [Units.coe_map, Idele.scalarAt_val, Idele.scalarAt_val]
    change Place.map _ h (algebraMap ℝ v.Comp x) = algebraMap ℝ w.Comp x
    let φ : v.Comp →+* w.Comp := Place.map _ h
    simpa only [Algebra.smul_def,mul_one,map_one] using
      map_real_smul φ (Place.continuous_map ..) (x : ℝ) 1

open Langlands.MGL

theorem split (t : Multiplicative ℝ) :
    (ad e).mgl (MGL.split n F t) = MGL.split n E t := by
  have fin : Module.finrank ℚ F = Module.finrank ℚ E :=
    LinearEquiv.finrank_eq {e.toAddEquiv with map_smul' := fun _ _ ↦ map_rat_smul e ..}
  change (ad e).mgl (scalar _ (splitUnit n F t)) = scalar _ (splitUnit n E t)
  rw [ContinuousRingEquiv.mgl_scalar]
  congr 1
  have uh (x : Idele F) : (ad e).units x = Idele.map e x := by
    apply Units.ext
    rw [Idele.map_val]; rfl
  rw [uh]
  change Idele.map e (Idele.split F _) = Idele.split E _
  rw [Idele.split_apply, Idele.split_apply, fin, archScalar]

@[expose] def ratMap : MGL n F ≃* MGL n E where
  toFun := MGL.map e
  invFun := MGL.map e.symm
  left_inv _ := Matrix.GeneralLinearGroup.ext fun _ _ ↦ e.symm_apply_apply _
  right_inv _ := Matrix.GeneralLinearGroup.ext fun _ _ ↦ e.apply_symm_apply _
  map_mul' := map_mul _

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport
