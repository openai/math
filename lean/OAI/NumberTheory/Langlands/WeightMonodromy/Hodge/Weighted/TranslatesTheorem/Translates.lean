module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Height
public import OAI.NumberTheory.Langlands.FrobeniusFunction.Translates
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.FRep.Geometric

/-!
# Class function criterion

The translate representation over ℚ, without semisimplicity.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

class TranslatesTheorem [PeriodRings] : Prop where
  geometric {p : ℕ} [Fact p.Prime] {f : AbsGal ℚ → QpBar p}
      (hf : FrobeniusFunction f)
      (h : HeightCondition (fun v => f v.aFrob) (primeDensityPlaces ℚ)) :
    (translateRep hf.finite).Geometric

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
