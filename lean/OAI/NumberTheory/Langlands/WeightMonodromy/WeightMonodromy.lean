module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.WDPurity

/-!
# Weight–monodromy: statement

Paper 7 Theorem A (`thm:purity`).
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open WeilDegree

section

variable [PeriodRings]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F))

structure GlobalWeight : Prop where
  weight_int : X.Simple → ∃ w : ℤ, X.arithWeight = w
  common {w : ℝ} (hd : X.dim ≠ 0)
      (h : ∀ Y : FRep _ _, Y.Simple → Y.IsSubquotient X → (Y.arithWeight : ℝ) = w) :
      (X.arithWeight : ℝ) = w ∧ ∃ i : ℤ, w = i

variable [LocalWDData] (v : FinPlace F)

/-- Purity formula, also for nonpositive degree. -/
structure PureAt (w : ℝ) : Prop where
  pure : (X.wd v).Pure w
  graded (g : LocalWeil v.Comp) (j : ℤ) (x) (hx : x ∈ ((X.wd v).gr j).roots g) :
      HasAllNorm x ((v.q : ℝ) ^ ((deg g : ℝ) * (w - (j : ℝ)) / 2))

structure LocalWeight : Prop where
  pure (hs : X.Simple) : PureAt X v X.arithWeight
  common {w : ℝ} (h : ∀ Y : FRep _ _, Y.Simple → Y.IsSubquotient X → (Y.arithWeight : ℝ) = w) :
      PureAt X v w
  weights (g : LocalWeil v.Comp) (x) (hx : x ∈ (X.wd v).r.roots g) :
      ∃ w : ℤ, HasAllNorm x ((v.q : ℝ) ^ ((deg g : ℝ) * (w : ℝ) / 2))
  effective (he : X.Effective)
      (g : LocalWeil v.Comp) (hg : 0 < deg g) (x) (hx : x ∈ (X.wd v).r.roots g) :
      IsIntegral ℤ x
  integral {a b : ℤ} (h : X.HTRange a b)
      (g : LocalWeil v.Comp) (hg : 0 < deg g) (x) (hx : x ∈ (X.wd v).r.roots g) :
      IsIntegral ℤ ((v.q : QpBar p) ^ (-deg g * a) * x) ∧
      IsIntegral ℤ ((v.q : QpBar p) ^ (deg g * b) / x)
  integral_graded {a b : ℤ} (h : X.HTRange a b)
      (g : LocalWeil v.Comp) (hg : 0 < deg g) (j : ℤ) (x) (hx : x ∈ ((X.wd v).gr j).roots g) :
      IsIntegral ℤ ((v.q : QpBar p) ^ (-deg g * a) * x) ∧
      IsIntegral ℤ ((v.q : QpBar p) ^ (deg g * b) / x)

end

/-- Theorem A restricted to places of residue characteristic p (the coefficient prime). -/
class CoeffWeightMonodromy [PeriodRings] [LocalWDData] : Prop where
  atPlace {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric)
      (v : FinPlace F) (hv : v.p.val = p) : LocalWeight X v

/-- Theorem A. -/
class GlobalWeightMonodromy [PeriodRings] [LocalWDData] : Prop where
  weight {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric) : GlobalWeight X
  atPlace {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (hg : X.Geometric) (v : FinPlace F) :
      LocalWeight X v

end OAI.NumberTheory.Langlands.WeightMonodromy
