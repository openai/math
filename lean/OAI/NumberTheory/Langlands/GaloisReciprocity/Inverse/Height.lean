module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.PolyHeight
public import OAI.NumberTheory.Langlands.FrobeniusFunction.Translates
public import OAI.NumberTheory.Langlands.FRep.Geometric

/-! Height criterion for geometricity of a class function (API).
Via the thick-sample bound in P7. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse

open WeightMonodromy

open Filter

class Height [PeriodRings] : Prop where
  geometric {p : ℕ} [Fact p.Prime] {f : AbsGal ℚ → QpBar p}
      (hf : FrobeniusFunction f) :
    LT.PolyHeight f →
    (∀ᶠ v : FinPlace ℚ in cofinite, IsIntegral ℤ (f v.aFrob)) →
    (translateRep hf.finite).Geometric

end OAI.NumberTheory.Langlands.GaloisReciprocity.Inverse
