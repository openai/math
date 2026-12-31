module

public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.WD.Fss
public import OAI.NumberTheory.Langlands.WDPurity

/-!
# Away purity for a single weight — interface

Component of P7 arithmetic purity (AW(i)).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open WeilDegree

structure SingleAwayProperties [LocalWDData] {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (X : FRep (QpBar p) (AbsGal F)) (v : FinPlace F) (w : ℕ) : Prop where
  pure : (X.wd v).Pure w
  fss : (X.wd v).Fss
  integral_wd (g : LocalWeil v.Comp) (hg : 0 < deg g) :
    ∀ x ∈ (X.wd v).r.roots g, IsIntegral ℤ x
  nilp : (X.wd v).N ^ (w+1) = 0

class SingleAwayTheorem [LocalWDData] : Prop where
  away {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}
    {ι : AlgClosure ℚ →+* QpBar p} {E : IntermediateField ℚ (AlgClosure ℚ)} {w : ℕ}
    (hok : X.TraceOK) (hw : X.GoodWeight w) (hb : X.IntegralBound ι E ((w : ℝ) / 2))
    (v : FinPlace F) (hv : v.p.val ≠ p) : SingleAwayProperties X v w

end OAI.NumberTheory.Langlands.WeightMonodromy
