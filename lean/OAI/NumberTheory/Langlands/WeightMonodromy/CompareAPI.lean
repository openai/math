module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chorus
public import OAI.NumberTheory.Langlands.FRep.Test
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.SampleSet
public import OAI.NumberTheory.Langlands.WDSize
public import OAI.ArithmeticGeometry.Langlands.PClosure

/-!
# Comparisons J and Gram

We need these only on data with no denominators. Indeed, in recognition,
powered rows are applied **before** J, giving integrality on the reference side
everywhere good. J handles comparison samples which may be completely separate
from the reference sample and arbitrarily sparse in scale; Gram uses cofinite samples.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open _root_.Filter Polynomial

variable {F : Type} [Field F] [NumberField F]
  {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
  {I I' : Type}
  (c : Chorus (QpBar p) (AbsGal F) I) (ι : AlgClosure ℚ →+* QpBar p)
  (c' : Chorus (QpBar p') (AbsGal F) I') (ι' : AlgClosure ℚ →+* QpBar p')

namespace Chorus

/-- Dense simple tuples, with finite ramification. -/
structure OK : Prop where
  full : c.Full
  cont (i) : (c.V i).IsContinuous
  ram (i) : (c.V i).FinitelyRamified

def Good (v : FinPlace F) : Prop :=
  ∀ w : FinPlace F, w.p.val = v.p.val →
    w.absRamIdx = 1 ∧ ∀ i, (c.V i).UnramifiedAt w

variable [Fintype I] [Fintype I']

/-- Rank on the translation representation. -/
def rank (v : FinPlace F) (f : (AlgClosure ℚ)[X]) : ℕ :=
  ∑ i, (c.V i).dim * (c.V i).testRank v.aFrob (f.map ι)

/-- Gram of rank vectors for arbitrary tests. -/
def gram (v w : FinPlace F) (f g : (AlgClosure ℚ)[X]) : ℕ :=
  ∑ i, (c.V i).testRank v.aFrob (f.map ι) * (c.V i).testRank w.aFrob (g.map ι)

/-- Matched integral values of polynomial growth on a filter of places. -/
def Matches (l : Filter (FinPlace F)) : Prop :=
  ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧
    ∃ β C : ℝ, 0 ≤ β ∧ 0 ≤ C ∧ ∀ᶠ v in l, ∃ t ∈ E,
      c.char v.aFrob = ι t ∧ c'.char v.aFrob = ι' t ∧ IsIntegral ℤ t ∧
        AllNormLe t (C * (v.q : ℝ) ^ β)

def Sampled : Prop :=
  ∃ S u, SampleSet S u ∧ c.Matches ι c' ι' (cofinite ⊓ 𝓟 S)

end Chorus

namespace Trace

/-- Rank comparison J (integral case). -/
structure RankJ : Prop where
  eq {F : Type} [Field F] [NumberField F]
      {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
      {I I' : Type} [Fintype I] [Fintype I']
      {c : Chorus (QpBar p) (AbsGal F) I} {ι : AlgClosure ℚ →+* QpBar p}
      {c' : Chorus (QpBar p') (AbsGal F) I'} {ι' : AlgClosure ℚ →+* QpBar p'}
      (h : c.OK) (h' : c'.OK) (hs : c.Sampled ι c' ι')
      {v} (hv : c.Good v) (hv' : c'.Good v) (f) :
    c.rank ι v f = c'.rank ι' v f

/-- Gram comparison (integral case). -/
structure Gram : Prop where
  eq {F : Type} [Field F] [NumberField F]
      {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
      {I I' : Type} [Fintype I] [Fintype I']
      {c : Chorus (QpBar p) (AbsGal F) I} {ι : AlgClosure ℚ →+* QpBar p}
      {c' : Chorus (QpBar p') (AbsGal F) I'} {ι' : AlgClosure ℚ →+* QpBar p'}
      (h : c.OK) (h' : c'.OK) (hs : c.Matches ι c' ι' (degreeOne F))
      {v w} (hv : c.Good v) (hv' : c'.Good v) (hw : c.Good w) (hw' : c'.Good w) (f g) :
    c.gram ι v w f g = c'.gram ι' v w f g

end Trace

end OAI.NumberTheory.Langlands.WeightMonodromy
