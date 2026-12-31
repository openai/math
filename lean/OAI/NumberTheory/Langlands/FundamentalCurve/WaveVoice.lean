module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Product.ProductSolo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Harmonic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Ground
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentTypes

/-! Positive invariant trace input from an eigenline. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Product

lemma voice_of_line {G : Ground} {H : Harmonic G.K} {x : H}
    (hx : x ≠ 0) (r : ∀ z, ∃ c : ℂ, H.ρ z x = c • x) :
    HasVoice G H := by
  refine ⟨ℂ ∙ x,inferInstance,⟨⟨⟨x,Submodule.mem_span_singleton_self _⟩,0,
    fun h => hx (congrArg Subtype.val h)⟩⟩,?_⟩
  intro z y hy
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨c,hc⟩ := r z
  rw [map_smul,hc,← mul_smul]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

namespace Tower.Level
open ED

public theorem hasVoice [Division] [HaveHeightSpectrum] [HaveWave]
    {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (L : T.Level) :
    HasVoice L.ground L.harmonic := by
  obtain ⟨x,t,hx,h⟩ := Wave.Realizes.exists_line L.heightRep
  have hn : x ≠ 0 := fun e => by rw [e, norm_zero] at hx; exact zero_ne_one hx
  exact voice_of_line hn fun z => ⟨_,h z⟩

end Tower.Level
end OAI.NumberTheory.Langlands.FundamentalCurve
