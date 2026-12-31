module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.HasSt
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
public import OAI.NumberTheory.Langlands.ArchGL.ModelAPI

/-! Export from P6 of the Steinberg input for probes. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open GlobalLanglandsGroup _root_.NumberField

private theorem local_st₂ [LocalReciprocityGL]
    (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [ScRec.Formal K] :
    ∃ L : Param (LocalWeil K), L.dim = 1 ∧ localRec (BZ.st₂ K) = L.sp 1 := by
  have hc := LocalReciprocityGL.canonical K
  obtain ⟨r, hr, _⟩ := hc.sc
  obtain ⟨L,h⟩ : ∃ L : Param (LocalWeil K), localRec (BZ.st₂ K) = L.sp 1 := by
    rw [hc.localRec_eq hr, BZ.st₂, ScRec.Formal.seg]
    exact ⟨_, rfl⟩
  refine ⟨L, ?_, h⟩
  have d := (LocalReciprocityGL.isRec K).dim (BZ.st₂ K)
  rw [h, Param.dim_sp, BZ.rank_st₂] at d
  omega

theorem hasSt [Spine] [ArchGL.Injectivity] {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
    (hf : ∀ (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K],
      ScRec.Formal K) :
    HasSt T.K where
  exists_st e v := by
    let := hf v.Comp
    obtain ⟨L, hd, hL⟩ := local_st₂ v.Comp
    obtain ⟨π, -, hv, hw⟩ := Spine.st.untwisted v
    refine ⟨(coeff T.K e π).toParam, L, hd, by rw [RecMatch.loc, hv, hL], fun w => ?_⟩
    refine ((Pu.ok e).arch le_top π w (Prolong.std T.K e w)).trans ?_
    rw [HilbDual.archParam, ArchGL.Of.archBlocks (hw w)]
    simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
