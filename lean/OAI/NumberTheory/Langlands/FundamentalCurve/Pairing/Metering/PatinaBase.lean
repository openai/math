module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Florid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Reference
public import OAI.NumberTheory.Langlands.Harmonic.Criterion
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Studio.Finale

/-!
# Attainment from short reference comparisons

Use the short-profile reference criterion; convolve, eliminate unary corrections,
decompose for all powers.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

open Forms CategoryTheory HeckeLFunctions CompactlySupported

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] [Points k] {K : Kit k}
  (m : Metering K) (d : C_c(K.G.Pt, ℝ) →ₗ[ℝ] ℝ)

/-- Equal weights imply alignment, using the analytic and short-reference inputs. -/
theorem patina [K.G.DivPull] [ContinuousConstSMul K.G.Z K.G.Pt]
    (v : m.Valid)
    (F : m.Florid d)
    (R : m.Refs d)
    (c : K.H.TensorCriterion)
    (h : ∀ b : C_c(K.G.Z, ℝ), TimeGroup.CylSmooth b →
      Schatten.IsTraceClass (graphOpR K.H b)) :
    m.AlignPowers d := by
  obtain ⟨p, hp, sh⟩ := R
  have S : Studio m d p := {
    toFlorid := F
    valid := v
    one := hp
    refCmp hU _ hf t b hit := by
      let := F.law (.pair _ hU)
      exact revere hU hf p v c h sh b t hit }
  exact S.align

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
