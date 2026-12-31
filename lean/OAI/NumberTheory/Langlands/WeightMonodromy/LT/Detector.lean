module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Timing
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Rep
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues

/-!
# Detector interface theorem
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Row coefficient sampled on arithmetic Frobenius. -/
noncomputable def scan (R : Rows (AbsGal F) K) (v : FinPlace F) : K :=
  R.coeff v.aFrob

structure RegularTest (R : Rows (AbsGal F) K) (v : FinPlace F) : Prop where
  finite : R.rep.FinitelyRamified
  good (w : FinPlace F) : w.p = v.p → w.absRamIdx = 1 ∧ R.rep.UnramifiedAt w

/-- Existence of a finite rule for any rationally
unramified test and strictly subcritical omission rate. -/
def Detector : Prop :=
  ∀ {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (c : Codec E K) (R : Rows (AbsGal F) K) (v : FinPlace F),
    RegularTest R v → ∀ δ : ℝ, 0 ≤ δ → δ * Fintype.card R.ι < 1 →
      ∃ C, Rule c (scan R) (minpoly K (R.act v.aFrob)) (Real.log v.q) δ C

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
