module

public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Powers
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.ArithmeticGeometry.Langlands.PEmbedding
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.ArithmeticGeometry.Langlands.Packing
import OAI.NumberTheory.Langlands.WeightMonodromy.RecognitionClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Main
import OAI.NumberTheory.Langlands.WeightMonodromy.ExactClosure

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits

open ArithmeticGeometry.Langlands

open scoped Period.Canonical LocalWD.Canonical

public theorem powers : Powers := by
  exact @provePowers _ _ recognitionTheorem goodPrimeTheorem weightMonodromy exactComparison

/-- Nonvacuity: compatible completion and codec as used with `powers`. -/
public theorem codec_at {E : Type} [Field E] [NumberField E]
    {p : ℕ} [Fact p.Prime] (σ : E →+* QpBar p) :
    ∃ (v : FinPlace E) (j : PEmbedding p v.Comp) (c : Codec E v.Comp),
      c.emb = algebraMap E v.Comp ∧ (resChar v.Comp).val = p ∧
        j.val.comp c.emb = σ := by
  obtain ⟨⟨v, j⟩, h⟩ := pEmbeddingRes_surjective σ
  obtain ⟨c,hc⟩ := Codec.exists_codec _ v.toPlace.denseRange
  exact ⟨v,j,c,hc,j.resChar_eq,by rw [hc]; exact h⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits
