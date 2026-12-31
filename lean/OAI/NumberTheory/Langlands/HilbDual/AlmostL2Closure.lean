module

public import OAI.NumberTheory.Langlands.HilbDual.AlmostL2
import OAI.NumberTheory.Langlands.BZ.TemperedTheoryClosure
import OAI.RepresentationTheory.Langlands.NonarchAdmissibilityClosure
import OAI.NumberTheory.Langlands.HilbRep.Smoothing
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OAI.LieTheory.Langlands.Lie
import OAI.NumberTheory.Langlands.ArchGL.Coeff

/-!
# Almost-square-integrability supplement
-/

namespace OAI.NumberTheory.Langlands.HilbDual

open _root_.MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  [MeasurableSpace K] [BorelSpace K] {n : ℕ}

public theorem almostL2_of_tempered (π : HilbDual (MGL n K)) (h : π.Tempered) :
    π.AlmostL2 := by
  rcases LocalFld.dichotomy K with hK|hK
  · obtain ⟨z,hz,hz'⟩ := NormedField.exists_norm_lt K (show (0:ℝ)<1 by norm_num)
    refine ⟨Units.mk0 z (norm_pos_iff.mp hz), hz', Set.range π.rep.sVal, π.rep.denseRange_sVal, ?_⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ p hp μ hμ
    have := hμ.haar
    rw [Measure.isMulLeftInvariant_eq_smul μ (MGL.localHaar n K), IntegrableOn,
      Measure.restrict_smul]
    apply Integrable.smul_measure_nnreal
    simp_rw [norm_inner_symm (𝕜 := ℂ) (π.rep.sVal x)]
    exact ArchGL.integrable_coeff (π.tempered_arch.mp h) π.unitary y x hp (pow_pos hz n)
  · have := BZ.temperedTheory K
    have had := RepresentationTheory.Langlands.hasNonarchAdmissibility
    exact π.almostL2_nonarch h

end OAI.NumberTheory.Langlands.HilbDual
