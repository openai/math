module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.HConjugate

/-! # Archimedean consequences of comparison on actual geometric systems -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate

open Matrix Groups

class ArchTheorem : Prop where
  comparison {K : IntermediateField ℚ ℂ} (hk : K ≤ qbar)
    {n : Type} [DecidableEq n] [Fintype n]
    {X : RSys K HT n} (hx : ArchGeometric K X) :
    X.ArchComparison

class HComparisonTheorem : Prop where
  comparison {n : Type} [DecidableEq n] [Fintype n]
    {X : HSys n} (hx : HGeometric X) : X.HComparison
  transport {n : Type} [DecidableEq n] [Fintype n] {σ : GalC} {X Y : HSys n}
    (h : HConjugate σ X Y) :
    RSys.Transport σ X Y (1 : Empty → GL n ℂ) X.group Y.group

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

theorem ArchGeometric.comparison [ArchTheorem] {X : RSys K HT n}
    (hx : ArchGeometric K X) (hk : K ≤ qbar) :
    X.ArchComparison := ArchTheorem.comparison hk hx

theorem HGeometric.hComparison [HComparisonTheorem] {X : HSys n} (hx : HGeometric X) :
    X.HComparison := HComparisonTheorem.comparison hx

theorem HConjugate.transport [HComparisonTheorem] {σ : GalC} {X Y : HSys n}
    (h : HConjugate σ X Y) :
    RSys.Transport σ X Y (1 : Empty → GL n ℂ) X.group Y.group :=
  HComparisonTheorem.transport h

end OAI.NumberTheory.Transcendence.MumfordTate
