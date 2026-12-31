module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SlitLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Classification
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Engine
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.PoissonPW
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RowClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Prime.PrimeFinal
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Fusion
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteExperiment.FiniteStateClosure
import OAI.NumberTheory.Langlands.FourierMeasure
import OAI.NumberTheory.Langlands.LieCompact

/-!
# Finite law: from angular inputs
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

public theorem prime_result (engine : Kernel.Engine) (rigid : AngularFinite) (poisson : PoissonPW)
    {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    (E : Experiments D) (h : FiniteHyp D)
    (ordinary : E.Ordinary) (branched : E.Branched) (adaptive : E.Adaptive) :
    ∃ (C : CG) (K : Kernel D C.G), ∃ q c d q' σ, K.Classification E q c d q' σ := by
  have : AtPrime D := ⟨h⟩
  obtain ⟨C,K,Q,hK,hQ⟩ :=
    FiniteExperiment.finite_state (D := D) ⟨E,ordinary,branched⟩
  have := h.compactLie
  have : IsCompactLie C.G :=
    IsCompactLie.of_surjective
      (Q.comp (⟨(kerTime D).subtype, continuous_subtype_val⟩ : kerTime D →ₜ* D)) hQ.onto
  have := rowPW C.G
  have : Kernel.MeasurePW C.G := ⟨measure_ext_of_integral_ρ⟩
  refine ⟨C,K,Q,?_⟩
  exact Kernel.Prime.law_of ⟨hK,ordinary⟩ hQ branched engine rigid poisson fusionTheorem adaptive

public theorem prime_slit (engine : Kernel.Engine) (rigid : AngularFinite) (poisson : PoissonPW) :
    FiniteSlitLaw := by
  intro D _ _ _ _ E h ordinary branched adaptive
  obtain ⟨C,_,_,_,_,q,σ,model⟩ := prime_result engine rigid poisson E h ordinary branched adaptive
  exact ⟨C.G, _, _, inferInstance, inferInstance, σ, q, model.sliceLaw⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
