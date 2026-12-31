module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Uniqueness
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Converse
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
import OAI.NumberTheory.Langlands.BZ.LetterBasic
import OAI.NumberTheory.Langlands.TwistBasic
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Separation.TestSeparation
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Separation.Detect
import OAI.NumberTheory.Langlands.SmRep.InductionUnitary
import OAI.NumberTheory.Langlands.SmRep.UnitaryBasic
import OAI.NumberTheory.Langlands.FiniteRS.IsMeasure
import OAI.NumberTheory.Langlands.Unimodular

/-! Whittaker separation and local converse: assembly. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open RepresentationTheory.Langlands

open BZ MGL Mirabolic _root_.MeasureTheory Separation

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}

private lemma test_unitary (ψ : AddCharacter K) : (Test ψ n).Unitarizable := by
  have h : (psiLine ψ n).Unitarizable := SmRep.unitarizable_char fun _ => ψ.norm_whit _
  rw [Test,← SmRep.twist_one (psiLine ψ n)]
  apply h.cind isClosed_unip.isClosedEmbedding_subtypeVal
  intro u
  rw [SmRep.relMod_unimodular,SmRep.modulus_eq_one]
  simp

variable [BasicTheory K] [GK.Theory]

private lemma theta (π : SmRep (MGL n K)) (hi : π.Irred) (hc : Cuspidal π) :
    Cuspidal (π.pull GK.theta) := by
  have h := (Irr.ofRep π).cuspidal_dual ((Irr.isIso_ofRep hi).bz_cuspidal_iff.mpr hc)
  rw [Irr.dual_ofRep hi] at h
  have ha := BasicTheory.admissible hi
  exact ((Irr.isIso_ofRep (hi.dual ha)).trans
    (GK.Theory.dual_isIso hi ha)).bz_cuspidal_iff.mp h

variable [HasNonarchAdmissibility]

public theorem separates [MeasurableSpace K] [BorelSpace K]
    (ψ : AddCharacter K) {μ : Measure (MGL n K)} (hμ : FiniteRS.IsMeasure μ) :
    Converse.Separates ψ μ :=
  separates_of_detect ψ hμ fun _ h => by
    obtain ⟨H,u,i,T⟩ := detect (test_countable ..) (test_unitary _) h
    exact ⟨_,HilbRep.sm_irred u i,T⟩

public theorem localConverse [FiniteRS.Theory] [Mirabolic.Theory] [EmbeddingTheory]
    {ψ : AddCharacter K} (hψ : ψ ≠ 1) : LocalConverse ψ := by
  borelize K
  intro π σ h e
  have hμ := FiniteRS.isMeasure_unipLocalQ (π.rank - 1) K
  exact Converse.of_separates (by omega) hψ hμ (separates ψ hμ)
    theta _ _ (by omega) (by omega)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
