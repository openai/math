module

public import OAI.NumberTheory.Langlands.FunArtin
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Weak
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.BaseProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.BoxProof
import OAI.NumberTheory.Langlands.LocInduction
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.TensorIndMackey
import OAI.NumberTheory.Langlands.MotionArc.ArcProperties

/-! # Strong Artin transfer via Galois projection -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun

open Langlands RepresentationTheory.Langlands

open Langlands.Param Isobar

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  (ι : ClosureHom ℚ F)

section

variable [HasLoc K] [LocCompatible K] (P : Param (AbsGal F))

theorem locFamily_gal :
    (P.comp (ZF.gal K ι)).locFamily = P.galoisFamily := by
  apply ParamFamily.ext
  · exact P.dim_comp _
  · funext v
    obtain ⟨g, e⟩ := LocCompatible.gal_fin (K := K) ι v v.toPlace.loc rfl
    ext x
    simp only [locFamily_finite, Param.locFin, char_comp, e, char_conj, galoisFamily, galoisLocal]
    rfl
  · funext v
    obtain ⟨g, e⟩ := LocCompatible.gal_inf (K := K) ι v v.toPlace.loc rfl
    ext x
    simp only [locFamily_infinite, Param.locInf, char_comp, e, char_conj, galoisFamily, galoisLocal]
    rfl

variable [HasCoeff K] [Corr K] [LocSM1 K] [ParamCorr K]

theorem artinCoeff :
    (artinLift P).HasCoefficient (P.comp (ZF.gal K ι)) :=
  ofParams_coeff (P.unitary_of_compact.comp _) (locFamily_gal ..)

variable [Stabilizers K] [WeakCorr K]

include K in
theorem artinTransfer : ArtinTransfer F := by
  let ι := ClosureHom.of (algebraMap ℚ F)
  have eq (P : Param (AbsGal F)) := (artinCoeff K ι P).eq
  have hs := (ZF.gal_surjective K ι).denseRange
  constructor
  · intro P
    exact (artinCoeff K ι P).solves (locFamily_gal ..)
  · intro P
    rw [(artinCoeff K ι P).cuspidal, simple_comp_of_denseRange _ _ hs]
  · intro P Q e
    apply comp_injective_of_denseRange _ hs
    dsimp only
    rw [← eq, ← eq, e]
  · apply globalParam_injective K ι
    rw [eq, comp_zero, globalParam_zero]
  · intro P Q
    apply globalParam_injective K ι
    rw [eq, globalParam_add, eq, eq, comp_add]
  · intro P
    apply globalParam_injective K ι
    rw [eq, globalParam_dual, eq, dual_comp]
  · intro P Q
    apply globalParam_injective K ι
    rw [eq, globalParam_box, eq, eq, comp_mul]
  · intro A
    apply globalParam_injective K ι
    rw [globalParam_box, eq, comp_one, mul_one]

end


private theorem good (f : ClosureHom F E) : GoodInd f.galMap :=
  ⟨⟨(f.galMap.continuous.isClosedEmbedding (f.injective_galMap f.finite)).isEmbedding,
     f.isOpen_range f.finite⟩,
   Subgroup.finiteIndex_of_finite_quotient
     (H := (f.openRange f.finite).toSubgroup)⟩

variable {K ι}
variable {κ : ClosureHom ℚ E}

private theorem mc (a : MotionArc K ι κ) :
    MackeyCondition a.f.galMap.toMonoidHom (ZF.gal K ι).toMonoidHom
      (fun _ : Unit ↦ (ZF.gal K κ).toMonoidHom)
      (fun _ ↦ a.map.toMonoidHom) (fun _ ↦ 1) where
  comm _ z := by rw [mul_one, one_mul]; exact a.gal_map z
  surj z := by
    obtain ⟨t, rfl⟩ := ZF.gal_surjective K ι z
    exact ⟨(), t, 1, by rw [map_one]; rfl⟩
  distinct _ := rfl
  stabilizer {i t h} e := by
    rw [mul_one, one_mul] at e
    obtain ⟨x, rfl⟩ := (a.mem_range_map t).mpr ⟨_, e.symm⟩
    exact ⟨x, rfl, a.f.injective_galMap a.f.finite ((a.gal_map x).symm.trans e)⟩

variable (K)
  [HasLoc K] [LocCompatible K] [LocMackey K]
  [HasCoeff K] [Corr K] [LocSM1 K] [ParamCorr K]

include K in
theorem artinField (f : ClosureHom F E) : ArtinField f := by
  let ι := ClosureHom.of (algebraMap ℚ F)
  let κ := ClosureHom.of (algebraMap ℚ E)
  obtain ⟨a, rfl⟩ := MotionArc.exists_arc K ι κ f
  have h := baseCoeff K a
  constructor
  · exact good _
  · intro P
    apply globalParam_injective K κ
    rw [(artinCoeff _ _ _).eq, (h.bc _).eq, (artinCoeff _ _ _).eq]
    ext z
    simp only [char_comp, a.gal_map]
  · intro P
    apply globalParam_injective K ι
    rw [(artinCoeff _ _ _).eq, (h.ai _).eq, (artinCoeff _ _ _).eq]
    simpa using P.ind_mackey _ _ (good _) (fun _ ↦ a.paramGoodInd) (mc a)
  · intro P
    apply globalParam_injective K ι
    rw [(artinCoeff _ _ _).eq, (h.ti _).eq, (artinCoeff _ _ _).eq]
    simpa using P.tind_mackey (good _) (fun _ ↦ a.paramGoodInd) (mc a)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun
