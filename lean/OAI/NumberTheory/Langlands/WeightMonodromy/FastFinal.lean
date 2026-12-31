module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Ranks.RankTest
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.HighBound
import OAI.NumberTheory.Langlands.WeightMonodromy.Main
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.RecognitionClosure

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Period.Canonical LocalWD.Canonical

public theorem polynomialRanks
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {U Y : FRep (QpBar p) (AbsGal F)} {i j : AlgClosure ℚ →+* QpBar p}
    (hg : U.Geometric) (hs : U.Simple) (he : U.Effective)
    (hg' : Y.Geometric) (hs' : Y.Simple) (he' : Y.Effective)
    (ht : U.SameTrace i Y j) (hd : U.dim = Y.dim)
    (v : FinPlace F) (hv : v.p.val = p) (g : LocalWeil v.Comp) (hp : 0 < WeilDegree.deg g) :
    Ranks.Match ((U.wd v).coinv.ρ g) i ((Y.wd v).coinv.ρ g) j := by
  have := goodPrimeTheorem
  have := periodBounds
  exact Ranks.match_poly hg hs he hg' hs' he' ht hd v hv g hp

open WeilDegree

public theorem sharpBound
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {α : ℝ}
    (hg : X.Geometric) (hs : X.Simple) (he : X.Effective) (hb : X.IntegralBound ι E α)
    (v : FinPlace F) (g : LocalWeil v.Comp) (hpos : 0 < deg g)
    (x) (hx : x ∈ (X.wd v).coinv.roots g) :
    IsIntegral ℤ x ∧ AllNormLe x ((v.q : ℝ) ^ ((deg g : ℝ)*α)) := by
  have := goodPrimeTheorem
  have := weightMonodromy
  have := recognitionTheorem
  exact highBound hg hs he hb v g hpos x hx

end OAI.NumberTheory.Langlands.WeightMonodromy
