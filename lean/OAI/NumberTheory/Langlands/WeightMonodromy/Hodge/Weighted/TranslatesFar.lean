module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.TranslatesTheorem.Translates

/-!
# Quantitative class function criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted


class TranslatesFar [PeriodRings] : Prop where
  separation {p : ℕ} [Fact p.Prime] {f : AbsGal ℚ → QpBar p}
      (hf : FrobeniusFunction f)
      (h : ¬ (translateRep hf.finite).Geometric) :
    Separation (fun v : FinPlace ℚ => f v.aFrob) Set.univ

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
