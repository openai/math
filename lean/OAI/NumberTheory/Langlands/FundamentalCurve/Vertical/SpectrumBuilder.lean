module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Spectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.CriterionAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HingeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Refraction
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.SpectralProof
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.LookProof

/-!
# Assembly of the geometric spectrum principle
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

theorem spectrum_of [DeviationAPI] [FocusSlopeAPI] [HaveTiltTrick] [ActiveTapeAPI]
    [GammaAPI] [CriterionAPI] [HingeAPI] [HaveAtlas]
    {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] : Spectrum T := by
  have : LookAPI := { looks := fun A _ _ e _ v _ hw => looks_of A e v hw }
  obtain ⟨A,_,_⟩ := HaveAtlas.valid T
  exact {
    spectral := fun d _ => spectral_of A d
    refracts := by
      intro I J _ _ x y e _ d _ r _ c _ m
      exact refracts_any A m d c }

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
