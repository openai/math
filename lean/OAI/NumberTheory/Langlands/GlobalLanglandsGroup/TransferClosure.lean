module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpectrumTransfer
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.SpectrumTransferProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source.ArenaExists
import OAI.NumberTheory.Langlands.LevelProj
import OAI.NumberTheory.Langlands.RealizationSmooth
import OAI.NumberTheory.Langlands.RegularClosure
import OAI.NumberTheory.Langlands.ReductionClosure

/-!
# Spectrum: transfer closure
-/

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open MGL _root_.MeasureTheory

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

lemma levels : Source.Levels F n where
  openK hm := (isOpen_finLevel n F hm.ne').mem_nhds (Subgroup.one_mem _)
  exists_level π := π.exists_level
  translates {_} hK {_} hm := HilbRep.exists_level_mapsTo hm hK
  complete π {_} hm := π.aLevel_completeSpace hm
  smooth _ r := r.smooth_ofArch
  cut_level {m} _ S := by
    let μ : ProbabilityMeasure (MGL n (Adele F)) := ⟨levelProb n F m, inferInstance⟩
    refine ⟨μ, fun Q ↦ ?_⟩
    have h x : Q.mean μ x = Q.π.levelProj m x :=
      (Q.mean_apply μ x).trans (Q.π.levelProj_apply m x).symm
    refine ⟨?_, ?_⟩
    · intro i x
      rw [h]
      exact S.preserves_fixed _ _ (Q.π.levelProj_mem_fixed _ _)
    · intro v hv
      rw [h]
      refine Q.π.levelProj_eq_self _ (fun k hk ↦ ?_)
      rw [← Q.π.aVal_aρ, Q.π.mem_aLevel_iff.mp hv k hk]

public theorem haveTransfer [NeZero n] : SpectrumTransfer F n := by
  have := levels F n
  have := haveAutoGrowth
  have := haveRegular
  have := haveAutoApprox
  have := hasFiniteVolume
  intro a
  exact spectrumTransfer (F := F) (n := n) fun _ h ↦ h.hasTransfer

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
