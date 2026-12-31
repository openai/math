module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OffIdentity.Identity
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FieldLaws
import OAI.NumberTheory.Langlands.Cyl

/-!
# Subgroup trace formula, including a sum-of-integrals version
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.MeasureTheory TimeGroup Filter Topology

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
    {V : HilbRep (TimeGroup K)}

lemma Wave.sub_off [Wave K] [Wave.AllTests V] [Wave.FieldLaws K] (H : OpenSubgroup K) :
    OffIdentity (V.resTime H) (Wave.omegaSub H) where
  finite := (Wave.FieldLaws.basic_sub H).finite
  traceClass hb := Wave.AllTests.traceClass_sub H hb
  identity hb hoff := (Wave.AllTests.identity_sub (V := V) H hb).symm.trans
    ((Wave.FieldLaws.basic_sub H).eq_integral hb (notMem_tsupport_iff_eventuallyEq.mpr hoff))

lemma OffIdentity.hasSum [T2Space K] {ι : Type*} [Countable ι] {μ : ι → Measure (TimeGroup K)}
    (h : OffIdentity V (Measure.sum μ)) {b : TimeGroup K → ℂ}
    (hb : CylTest b) (hoff : b =ᶠ[𝓝 1] 0) :
    (∀ i, Integrable b (μ i)) ∧ HasSum (fun i => ∫ z, b z ∂μ i)
      (Wave.poleIntegral b - Schatten.trace (V.timeAverage b)) := by
  have hi := h.finite.integrable hb.continuous hb.hasCompactSupport
    (notMem_tsupport_iff_eventuallyEq.mpr hoff)
  rw [h.identity hb hoff]
  exact ⟨fun i => hi.mono_measure (Measure.le_sum _ i), hasSum_integral_measure hi⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
