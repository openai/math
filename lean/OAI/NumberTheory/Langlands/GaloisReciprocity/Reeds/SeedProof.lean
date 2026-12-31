module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.Seed
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.StExists.StAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.ArchGL.ModelAPI
import OAI.NumberTheory.Langlands.Param.Sp

/-! # Seed from P6 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds

open GlobalLanglandsGroup _root_.NumberField

lemma local_st₂ [LocalReciprocityGL]
    (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [ScRec.Formal K] :
    localRec (BZ.st₂ K) = Param.sp 1 1 := by
  have hc := LocalReciprocityGL.canonical K
  obtain ⟨r, hr, _⟩ := hc.sc
  rw [hc.localRec_eq hr, BZ.st₂, ScRec.Formal.seg]
  let σ := BZ.UPCusp.triv K
  have e : σ.toIrr = .ofChar 1 := by
    apply BZ.Irr.ofRep_congr
    refine ⟨⟨LinearEquiv.refl ℂ ℂ, fun _ x => ?_⟩⟩
    exact (one_mul (show ℂ from x)).symm
  have u := ScRec.Formal.usc r σ
  rw [e, (ScRec.Formal.isRec r).ofChar, LocalChar.toParam_one, Param.sp_inj_left] at u
  change ((r.equiv σ).toParam.twist ↑(0 : ℝ)).sp 1 = _
  rw [← u]
  simp

lemma seed_of [LocalReciprocityGL] [ArchGL.Injectivity]
    (st : StExists)
    (formal : ∀ (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K],
      ScRec.Formal K) : Seed := by
  intro v
  let := formal v.Comp
  obtain ⟨π, -, hv, hw⟩ := st.untwisted v
  refine ⟨π, ?_, fun w => ?_⟩
  · change localRec (π.loc v).toIrr = _
    rw [hv, local_st₂]
  · change (π.loc w).archParam = _
    rw [HilbDual.archParam, ArchGL.Of.archBlocks (hw w)]
    simp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds
