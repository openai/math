module

public import OAI.NumberTheory.Langlands.Lines
public import OAI.NumberTheory.Langlands.CoreArchAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPicard.Loc
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardAb.Ab

import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.Param.ArchWeights
import OAI.NumberTheory.Langlands.Param.TimeTrivialBasic
import OAI.NumberTheory.Langlands.LocalWeil.ClassArch

/-! # Picard and vanishing of radial parameter -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GroupTheory.Langlands Langlands

open Langlands.GlobalLanglandsGroup Langlands.ArchBlock _root_.NumberField Langlands.LocalWeil
open scoped NNReal

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F} {P : Param (ZF K e)}

lemma det_arch (h : P.HasRadial 0) (v : InfinitePlace F) {z : ℂˣ}
    (hz : z.val = ‖z.val‖) :
    P.det (locInf K e v (ofComplex _ z)) = 1 := by
  have e' : (P.locInf v).det = _ := P.det_comp (locInf K e v)
  refine (DFunLike.congr_fun e'.symm _).trans ?_
  rw [ ← Param.prod_roots,
    Param.roots_ofComplex, ← Param.archWeights_comp _ _ _ (isometry_archEmb _)]
  apply Multiset.prod_eq_one
  simp only [Multiset.mem_map]
  rintro _ ⟨a,ha,rfl⟩
  have he : z.val / (‖z.val‖ : ℂ) = 1 := by rw [← hz, div_self z.ne_zero]
  simp [weightChar,he,h _ _ ha]

lemma scalar (v : InfinitePlace F) (x : ℝ≥0ˣ) :
    ∃ z : ℂˣ, z.val = ‖z.val‖ ∧
      classGeom _ (ofComplex v.Comp z) = Idele.scalarAt v x := by
  let r : ℝ := x
  have hr : 0 < r := by dsimp [r]; exact_mod_cast pos_iff_ne_zero.mpr x.ne_zero
  have e : archEmb v.Comp (Idele.scalarAt v x) = (r : ℂ) := by
    rw [Idele.scalarAt_val,algebraMap_real,archEmb_realHom]
  rcases absDegree_arch v.Comp with h|h
  · let z := Units.mk0 (Real.sqrt r : ℂ) (by exact_mod_cast (Real.sqrt_pos.mpr hr).ne')
    refine ⟨z,?_,Units.ext ((archEmb _).injective ?_)⟩
    · simp [z,abs_of_nonneg (Real.sqrt_nonneg _)]
    · rw [archEmb_classGeom_real h,e]
      change (Complex.normSq (Real.sqrt r : ℂ) : ℂ) = _
      rw [Complex.normSq_ofReal,Real.mul_self_sqrt hr.le]
  · refine ⟨Units.mk0 (r : ℂ) (by exact_mod_cast hr.ne'), ?_,Units.ext ((archEmb _).injective ?_)⟩
    · simp [abs_of_pos hr]
    · rw [archEmb_classGeom_complex h,e]; rfl

variable [HasPicard K] [Picard K] [PicardAb K] [LocPicard K]

lemma det_time (h : P.HasRadial 0) (t : Multiplicative ℝ) :
    P.det (t,1) = 1 := by
  let χ := (PicardAb.geom e).lift P.detUnit
  have hc (v : InfinitePlace F) (x : ℝ≥0ˣ) :
      χ (IdeleClass.single v (Idele.scalarAt v x)) = 1 := by
    obtain ⟨z,hz,e'⟩ := scalar v x
    rw [← e', ← LocPicard.inf (K := K) e]
    unfold χ
    rw [IsTopAb.lift_apply]
    exact Units.ext (det_arch h v hz)
  have hsplit : χ (IdeleClass.sectionTime F t) = 1 := by
    rw [← IdeleClass.mk_sectionTime,Idele.sectionTime_apply,Idele.split_apply',
      Idele.archScalar_apply,map_prod,map_prod]
    exact Finset.prod_eq_one fun v _ => hc v _
  have hh : P.detUnit (t,1) = 1 := by
    rw [← (PicardAb.geom e).lift_apply,picardGeom_apply,Picard.split,map_inv,hsplit,inv_one]
  exact congrArg Units.val hh

variable [ArchAPI K]

lemma radial_time (h : P.HasRadial 0) : P.TimeTrivial := by
  induction P using Param.simple_induction with
  | zero => simp
  | simple _ hs => exact hs.timeTrivial_iff.mpr (det_time h)
  | add _ _ ih jh =>
    obtain ⟨h₁,h₂⟩ := Param.hasRadial_add.mp h
    exact (ih h₁).add (jh h₂)

public theorem timeAPI_of_picard : TimeAPI K where
  timeTrivial := by
    intro _ _ _ _ _ _ h
    apply radial_time
    intro σ a ha
    rw [Param.archWeights_twist] at ha
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
    simp [h _ _ hb,neg_div]

end OAI.NumberTheory.Langlands.GaloisReciprocity
