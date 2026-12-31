module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.TraceData.Trace
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Finite
public import OAI.NumberTheory.Langlands.Param.ParamGood
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs

/-! First trace recovery proposition. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery

open _root_.Filter _root_.NumberField

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Stabilizers K] [FullLocal K] (X : URep.Class (RZ K))

/-- For X as in pres:recover, a recovery, its uniqueness characterization,
and the identification of its components. -/
structure Recovers (D : TraceData) : Prop where
  good : D.Good X.dim
  cofinite : ∀ᶠ v : FinPlace ℚ in cofinite, ∀ f ∈ frobs K (.id ℚ) v, D.b (v.p, 1) = X.char f
  unique (D' : TraceData) (h : D'.Good X.dim) (s : Set Nat.Primes) (hs : IsSparse s)
    (agrees : ∀ᶠ v : FinPlace ℚ in Filter.cofinite, v.p ∉ s →
      ∃ f ∈ frobs K (.id ℚ) v, D'.b (v.p, 1) = X.char f) : D' = D

  goodPlaces (v : FinPlace ℚ) (hv : X.dual.toParam.GoodAt v)
    (f : RZ K) (hf : f ∈ frobs K (.id ℚ) v) :
    D.b (v.p, 1) = X.char f

  powers (v : FinPlace ℚ) (j : ℕ+) :
    D.b (v.p, j) = ((X.dual.euler.roots v).map (· ^ (j:ℕ))).sum
  conductor : D.N = X.dual.euler.conductor
  shifts : D.shifts = X.dual.euler.shifts
  divisor (s : ℂ) :
    (X.dual.euler.completedCentered.ord s : ℝ) =
      if s.re = 1/2 then D.mass s.im else 0

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery
