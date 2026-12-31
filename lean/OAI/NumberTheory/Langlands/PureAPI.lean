module

public import OAI.NumberTheory.Langlands.FRep.Data
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.Weights
public import OAI.NumberTheory.Langlands.FRep.Positive
public import OAI.NumberTheory.Langlands.FRep.Dagger
public import OAI.NumberTheory.Langlands.FRep.DPlus
public import OAI.NumberTheory.Langlands.FRep.FRepFactors
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs

/-!
# Analytic continuation, functional equation and zeros/poles for pure representations

Strengthening the analytic part of P8 Hasse–Weil. Also used for P9, so
we include the numerical gamma comparison at zero for reflection
(P9 mixed `mx:gamma`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace EulerData

variable {F : Type} [Field F] [NumberField F]

/-- Hasse–Weil completion at geometric weight w (P8 hasse-completion). -/
def Lambda (D : EulerData F) (w : ℤ) : MerUnits :=
  D.conductorFactor.translate (-((w + 1)/2 : ℂ)) * D.archFactor * D.L

/-- Continuation, zeros and poles for the pure L-function. -/
structure PureLaw (D : EulerData F) (w : ℤ) (t : ℕ) : Prop where
  growth : D.HasGrowth ((w:ℝ)/2)
  arch (a : ℂ) : a ∈ D.shifts → a.im = 0 ∧ -(w : ℝ)/2 ≤ a.re
  continuation : D.HasContinuation
  /-- Vanishing order at the left endpoint (negative means pole). -/
  left : (D.Lambda w).ord (w/2) = -(t : ℤ)
  right : (D.Lambda w).ord (w/2+1) = -(t : ℤ)
  poles {s : ℂ} : (D.Lambda w).ord s < 0 → s = w/2 ∨ s = w/2+1
  zeros {s : ℂ} : 0 < (D.Lambda w).ord s → s.re = (w+1)/2
  right_L : D.L.ord (w/2+1) = -(t : ℤ)
  poles_L {s : ℂ} : D.L.ord s < 0 → s = w/2+1

end EulerData

namespace FRep

variable [PeriodRings] [LocalWDData]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  (X : FRep (QpBar p) (AbsGal F))
  (ι : QpBar p ≃+* ℂ)

/-- Hasse–Weil pole multiplicity (invariants on the semisimplification,
after Tate twist). -/
def tateRank (w : ℤ) : ℕ :=
  if Even w then (X.ss.tate (w/2)).h0 else 0

/-- Data laws and reflection at the Tate dual. -/
structure PureLaw (w : ℤ) : Prop
    extends EulerData.PureLaw (X.pureData ι w) w (X.tateRank w) where
  support : (Function.support fun v => (X.wd v).artin).Finite
  fe : ∃ ε : ℂˣ, ‖(ε:ℂ)‖ = 1 ∧
    (X.pureData ι w).Lambda w = MerUnits.const ε *
      ((X.dagger.pureData ι (-w-2)).Lambda (-w-2)).reflect 0
  gamma :
    (X.pureData ι w).archFactor.ord 0 - (X.dagger.pureData ι (-w-2)).archFactor.ord 0
      = (X.posHT : ℤ) - X.dPlus

end FRep

/-- Analytic properties for pure geometric representations.
No global semisimplicity hypothesis. -/
class PureAnalytic [PeriodRings] [LocalWDData] : Prop where
  law {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {w : ℤ} :
    X.Geometric → X.HasWeight ι w → X.PureLaw ι w

theorem FRep.Geometric.pureLaw [PeriodRings] [LocalWDData] [PureAnalytic]
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {w : ℤ}
    (h : X.Geometric) (hw : X.HasWeight ι w) : X.PureLaw ι w := PureAnalytic.law h hw

end OAI.NumberTheory.Langlands
