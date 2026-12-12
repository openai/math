module

public import OAI.NumberTheory.Transcendence.PeriodSystems.DeRhamCharts
public import OAI.NumberTheory.Transcendence.PeriodSystems.AdmissibleVariations

/-!
# Admissible framed period systems

The Betti bases, comparison and Hodge variation of a marked pair family
are realized by an atlas of de Rham charts with compatible transitions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open Matrix Groups

/-- A framed pair system with compatible Betti, de Rham and Hodge data. -/
structure AdmissiblePeriodSystem (W : MarkedBase) (n : Type) [DecidableEq n] [Fintype n]
    extends MarkedPairFamily W n, FramedPeriodSystem W n where
  /-- In particular, the designated Frames `U : P.Frame n` with
  `IsFrame U` form a cover, and are stable under pullback. -/
  valid : toFramedPeriodSystem.Valid
  /-- Actual HasLocalBettiBasis local system. -/
  betti : toMarkedPairFamily.HasLocalBettiBasis
  /-- Shifts read the HasLocalBettiBasis marking basis transitions. -/
  jumps (t u : W.Cover) (e : W.coveringPoint t = W.coveringPoint u) :
    (shift t u e).val = (toMarkedPairFamily.basisTransition t u e).map (algebraMap ℚ ℂ)
  /-- IsAdmissibleVariation in HasLocalBettiBasis coordinates. -/
  mhs : W.Cover → MHS n
  action (t : W.Cover) (a : HT) : (mhs t).action a = torus t a
  vmhs : IsAdmissibleVariation mhs shift
  /-- For each designated frame, actual de Rham data on the probe. -/
  deRhamChart {K : IntermediateField ℚ ℂ} {P : AffineProbe W K} {U : P.Frame n} (h : IsFrame U) :
    DeRhamChart toMarkedPairFamily P
  deRhamChart_compatible {K : IntermediateField ℚ ℂ} {P : AffineProbe W K} {U : P.Frame n} (h : IsFrame U) :
    (deRhamChart h).IsCompatible U
  /-- Algebraic transition matrices between any two patches (along
  any probe morphism); see equations below. -/
  gauge {K L : IntermediateField ℚ ℂ} {P : AffineProbe W K} {Q : AffineProbe W L}
    (g : P.Hom Q) {U : P.Frame n} {V : Q.Frame n} (h : IsFrame U) (k : IsFrame V) : GL n P.A
  transition {K L : IntermediateField ℚ ℂ} {P : AffineProbe W K} {Q : AffineProbe W L}
    (g : P.Hom Q) {U : P.Frame n} {V : Q.Frame n} (h : IsFrame U) (k : IsFrame V) :
    DeRhamChart.Transition g U V (deRhamChart h) (deRhamChart k) (gauge g h k)
  normalize {K L : IntermediateField ℚ ℂ} {P : AffineProbe W K} {Q : AffineProbe W L}
    (g : P.Hom Q) {U : P.Frame n} {V : Q.Frame n} (h : IsFrame U) (k : IsFrame V) :
    U = V ∘ g.map → gauge g h k = 1
  cocycle {K L N : IntermediateField ℚ ℂ} {P : AffineProbe W K} {Q : AffineProbe W L} {R : AffineProbe W N}
    (g : P.Hom Q) (g' : Q.Hom R) {U : P.Frame n} {V : Q.Frame n} {Z : R.Frame n}
    (h : IsFrame U) (k : IsFrame V) (j : IsFrame Z) :
    gauge (g.trans g') h j = gauge g h k * GeneralLinearGroup.map g.r (gauge g' k j)

end OAI.NumberTheory.Transcendence.PeriodSystems
