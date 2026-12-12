module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.IsMixedTate
public import OAI.NumberTheory.Transcendence.Curves.Integrals.PathOps
public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Period
public import OAI.NumberTheory.Transcendence.Shared.Logs

/-! # Mixed Tate inputs to transcendence arguments -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups Curves
open scoped ComplexConjugate

def MTGeo : Prop := IsMixedTate ≤ MumfordTate.HGeometric

def MTTate : Prop := IsMixedTate hTate

def MTFrames : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {X : HSys n},
    IsMixedTate X → ∃ (i : FI) (P : TMatrix i), X.Isomorphic P.toSys

def MTLogs : Prop := ∀ {z : ℂ}, z ∈ logSpace → IsMixedTate (kummer z)

def MTKummer : Prop := ∀ {z : ℂ}, IsMixedTate (kummer z) ↔ z ∈ logSpace

def MTPaths : Prop :=
  ∀ {α : Type} [Finite α] [DecidableEq α] {p : α ↪ ℂ} {x y : Endpoint ℂ},
    (∀ i, p i ∈ qbar) → x.Over qbar → y.Over qbar →
    ∀ n, IsMixedTate (pathMatrix p x y n).toSys

def MTCurve : Prop :=
  IsMixedTate.periodField ≤ Curves.periodField

def MTConj : Prop :=
  ∀ {z : ℂ}, z ∈ IsMixedTate.periodField → conj z ∈ IsMixedTate.periodField

end OAI.NumberTheory.Transcendence.MixedTate
