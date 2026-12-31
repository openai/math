module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.WaveAPI
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Assembly
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TransferClosure
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Column.WaveProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermRefine
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermDiag
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermProject
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermArch
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermSupport
import OAI.NumberTheory.Langlands.RealizationBasic
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.AdelicHeight
import OAI.LieTheory.Langlands.HaarClosure
import OAI.NumberTheory.Langlands.MGL.MirabolicClosure
import OAI.NumberTheory.Langlands.MGL.ThetaClosure
import OAI.NumberTheory.Langlands.MGL.ArchClosure
import OAI.NumberTheory.Langlands.CuspClosure
import OAI.NumberTheory.Langlands.ReductionClosure
import OAI.NumberTheory.Langlands.AutoClosure
import OAI.Analysis.Langlands.Pontryagin
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.RepresentationTheory.Langlands.AdjunctionClosure
import OAI.NumberTheory.Langlands.BZ.LengthTheoryClosure
import OAI.NumberTheory.Langlands.BZ.MultisupportClosure
import OAI.NumberTheory.Langlands.BZ.HopfTheoryClosure
import OAI.NumberTheory.Langlands.BZ.SupportProof

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Analysis.Langlands LieTheory.Langlands RepresentationTheory.Langlands

open Term MGL

theorem waveObstacle (F : Type) [Field F] [NumberField F] (n : ℕ) [NeZero n] :
    WaveObstacle F n := by
  have := haveUnipotentDHaar F
  have := haveMirabolic F
  have := haveTheta F
  have := haveArchDecay F
  have := cuspDecay
  have := haveCuspDecomp
  have := haveAutoGrowth
  have := haveAutoApprox
  have := hasFiniteVolume
  have := hasFlath
  have := hasNonarchAdmissibility
  have := hasArchAdjunction
  intro ψ W hW
  refine waveObstacle_assemble ?_ (fun _ r => r.continuous) ?_ (haveTransfer F n) Column.total hW
  · intro g
    unfold qheight
    rw [← contragredient.surjective.iInf_comp]
    simp only [← contragredient_rat, ← map_mul, height_contragredient]
  · intro σ r hr
    obtain ⟨ι, _, _, s, hs, ⟨p⟩⟩ := packets σ (haveRefine σ)
      (haveDiagonalize pontryaginAPI BZ.lengthTheory σ) (haveProject σ) r hr
    refine p.support BZ.multisupport ?_ hs
    intro K _
    have := BZ.hopfTheory K
    exact BZ.supportTheory_of_hopf

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
