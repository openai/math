module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.WD.Sub
public import OAI.NumberTheory.Langlands.Jordan.Defs

/-!
# Power and rank test conclusions

Interface between the two period estimates and weight–monodromy / exact compatibility.
Single-representation version (also used on constituents of a tensor square).
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open WeilDegree Jordan

class PeriodBounds [PeriodRings] [LocalWDData] : Prop where
  /-- Integrality and sharp growth for roots on the monodromy coinvariants. -/
  bound {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
      {E : IntermediateField ℚ (AlgClosure ℚ)} {α : ℕ}
      (hg : X.Geometric) (hs : X.Simple) (he : X.Effective)
      (hb : X.IntegralBound ι E α)
      (v : FinPlace F) (hv : v.p.val = p) (g : LocalWeil v.Comp) (hpos : 0 < deg g)
      (x) (hx : x ∈ (X.wd v).coinv.roots g) :
      IsIntegral ℤ x ∧ AllNormLe x ((v.q : ℝ) ^ (deg g * (α : ℤ)))
  /-- Comparing nullity and rank on coinvariants; one-sided for cross-prime comparison. -/
  ranks {F : Type} [Field F] [NumberField F] {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
      {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
      {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
      {E : IntermediateField ℚ (AlgClosure ℚ)} {α : ℕ}
      (hg : X.Geometric) (hs : X.Simple) (he : X.Effective)
      (hg' : Y.Geometric) (hs' : Y.Simple) (he' : Y.Effective)
      (hb : X.IntegralBound ι E α)
      (ht : X.SameTrace ι Y ι') (hd : X.dim = Y.dim)
      (v : FinPlace F) (hv : v.p.val = p) (g : LocalWeil v.Comp) (hpos : 0 < deg g)
      (β : AlgClosure ℚ) (n : ℕ) :
      nullity ((Y.wd v).coinv.ρ g) (ι' β) n ≤
        nullity ((X.wd v).coinv.ρ g) (ι β) n ∧
      (Y.wd v).coinv.dim - nullity ((Y.wd v).coinv.ρ g) (ι' β) n ≤
        (X.wd v).coinv.dim - nullity ((X.wd v).coinv.ρ g) (ι β) n

end OAI.NumberTheory.Langlands.WeightMonodromy
