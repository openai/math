module

public import OAI.NumberTheory.Langlands.FRep.LocalWDGlobal
public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.TraceSpectra
public import OAI.NumberTheory.Langlands.WD.Sub

/-!
# Interface: coinvariant comparison and rigidity

For the away theorem and independence/recognition results of P7.
The quotient by the image of N is denoted `.coinv`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open WeilDegree

/-- Algebraicity and comparison, including Jordan blocks, of the Weil action on coinvariants. -/
class Coinvar [LocalWDData] : Prop where
  match_jordan {F : Type} [Field F] [NumberField F]
    {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar p') (AbsGal F)}
    {ι : AlgClosure ℚ →+* QpBar p} {ι' : AlgClosure ℚ →+* QpBar p'}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}
    (hx : X.TraceOK) (sx : X.Simple) (hy : Y.TraceOK) (sy : Y.Simple)
    (hd : X.dim = Y.dim) (hb : X.IntegralBound ι E β)
    (ht : X.SameTrace ι Y ι')
    (v : FinPlace F) (hv : v.p.val ≠ p) (hv' : v.p.val ≠ p')
    (w : LocalWeil v.Comp) :
    SameJordan ι ι' ((X.wd v).coinv.ρ w) ((Y.wd v).coinv.ρ w)

/-- Integrality and the sharp archimedean bound (over ℚ); if all conjugates
saturate the bound then also no nontrivial Jordan block for that eigenvalue. -/
class EdgeJordan [LocalWDData] : Prop where
  edge {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal ℚ)}
    {ι : AlgClosure ℚ →+* QpBar p} {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}
    (hx : X.TraceOK) (sx : X.Simple) (hb : X.IntegralBound ι E β)
    (v : FinPlace ℚ) (hv : v.p.val ≠ p)
    (w : LocalWeil v.Comp) (hw : 0 < deg w)
    (x : QpBar p) (hr : x ∈ (X.wd v).coinv.roots w) :
    IsIntegral ℤ x ∧ AllNormLe x ((v.q : ℝ) ^ ((deg w : ℝ) * β)) ∧
    (HasAllNorm x ((v.q : ℝ) ^ ((deg w : ℝ) * β)) →
      (minpoly (QpBar p) ((X.wd v).coinv.ρ w)).rootMultiplicity x ≤ 1)

end OAI.NumberTheory.Langlands.WeightMonodromy
