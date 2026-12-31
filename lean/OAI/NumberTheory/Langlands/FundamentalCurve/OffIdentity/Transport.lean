module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OffIdentity.Identity
import OAI.NumberTheory.Langlands.TimeGroup.DriftTest
import OAI.NumberTheory.Langlands.TimeGroup.LiftMeasure
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.Schatten.Trace

/-!
# Trace determination from an intertwining equivalence
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.OffIdentity

open _root_.MeasureTheory TimeGroup Filter Topology

variable {K H : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
    [Group H] [TopologicalSpace H] [MeasurableSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [BorelSpace H]
    {V : HilbRep (TimeGroup K)} {V' : HilbRep (TimeGroup H)}
    {μ : Measure (TimeGroup K)} {μ' : Measure (TimeGroup H)}

private lemma extC [T2Space K] [SecondCountableTopology K]
    {ν : Measure (TimeGroup K)} (hm : FiniteOffOne μ) (hn : FiniteOffOne ν)
    (he : ∀ b : TimeGroup K → ℂ, CylTest b → b =ᶠ[𝓝 1] 0 →
      ∫ z, b z ∂μ = ∫ z, b z ∂ν) : μ = ν := by
  refine measure_ext hm hn fun f hf hoff => ?_
  rw [notMem_tsupport_iff_eventuallyEq] at hoff
  have hb : CylTest (fun z => (f z : ℂ)) :=
    hf.postcomp Complex.ofRealCLM.contDiff Complex.ofReal_zero
  specialize he _ hb (by filter_upwards [hoff] with z hz; simp [hz])
  simpa [integral_complex_ofReal] using he

private lemma conjugate {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {S : E →L[ℂ] E} {T : F →L[ℂ] F} (h : Schatten.IsTraceClass S)
    (L : E ≃L[ℂ] F) (he : ∀ x, L (S x) = T (L x)) :
    Schatten.trace S = Schatten.trace T := by
  let a := L.toContinuousLinearMap.comp S
  let j := L.symm.toContinuousLinearMap
  have hj : j.comp a = S := by ext x; exact L.symm_apply_apply _
  have ht : a.comp j = T := by
    ext y
    change L (S (L.symm y)) = T y
    rw [he, L.apply_symm_apply]
  rw [← hj, ← ht]
  exact ((h.comp_left _).trace_comp_comm _).symm

/-- The trace formula determines the measure from the time map and
representation (even allowing topological, not unitary, equivalence). -/
public lemma transport [T2Space H] [SecondCountableTopology H]
    (h : OffIdentity V μ) (h' : OffIdentity V' μ')
    (φ : TimeGroup K ≃ₜ* TimeGroup H) (ht : ∀ z, (φ z).1 = z.1)
    (L : V ≃L[ℂ] V') (he : ∀ z x, L (V.ρ z x) = V'.ρ (φ z) (L x)) :
    μ.map φ = μ' := by
  let p : TimeGroup K →ₜ* TimeGroup H := ⟨φ.toMonoidHom, φ.continuous⟩
  have hp : TimePreserving p := ⟨ht⟩
  have em : MeasurableEmbedding φ := φ.toHomeomorph.measurableEmbedding
  have mp : MeasurePreserving φ (kappa K) (kappa H) := hp.drift_volume φ.surjective
  have fin : FiniteOffOne (μ.map φ) := by
    constructor
    · have hs : φ ⁻¹' {1} = {1} := Set.ext fun z => map_eq_one_iff _ φ.injective
      rw [em.map_apply, hs, h.finite.zero]
    · intro s hs ho
      rw [em.map_apply]
      exact h.finite.lt_top (hp.isProperMap.isCompact_preimage hs)
        (by simpa using ho)
  refine extC fin h'.finite fun b hb hoff => ?_
  have hc : CylTest (b ∘ φ) := hb.driftPull hp
  have co : (b ∘ φ) =ᶠ[𝓝 1] 0 :=
    (show Tendsto φ (𝓝 1) (𝓝 1) by simpa using (map_continuous φ).tendsto 1).eventually hoff
  rw [em.integral_map]
  change ∫ z, (b ∘ φ) z ∂μ = _
  rw [← h.identity hc co, ← h'.identity hb hoff]
  congr 1
  · unfold Wave.poleIntegral
    rw [← mp.integral_comp em]
    simp only [ht, Function.comp_apply]
  · refine conjugate (h.traceClass hc) L fun x => ?_
    rw [V.timeAverage_apply hc.continuous hc.hasCompactSupport,
      V'.timeAverage_apply hb.continuous hb.hasCompactSupport,
      ← mp.integral_comp em, ← L.integral_comp_comm]
    simp_rw [map_smul, he, map_inv, Function.comp_apply]

end OAI.NumberTheory.Langlands.FundamentalCurve.OffIdentity
