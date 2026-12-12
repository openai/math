module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Paired
public import OAI.NumberTheory.Transcendence.Exponential.Peak.PeriodSpec
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Drive
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Adapter

/-! # Paired peak drive: internal interfaces -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

def AdapterExists : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {ι : Type} [DecidableEq ι] [Fintype ι] (X : Pair K p ι) ρ,
    X.Peaked ρ → X.HasAdapter ρ

def AdapterReady : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {ι : Type} [DecidableEq ι] [Fintype ι] (X : Pair K p ι) ρ,
    X.HasAdapter ρ → X.Ready ρ

def PeakReady : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {ι : Type} [DecidableEq ι] [Fintype ι] (X : Pair K p ι) ρ,
    X.Peaked ρ →
      (∀ i j, X.left.P i j ∈ Curves.periodField) ∧
      (∀ i j, X.right.P i j ∈ Curves.periodField) ∧ X.Ready ρ

theorem PeakReady.assemblyStep (per : PeakPeriods) (ad : AdapterExists) (ready : AdapterReady) :
    PeakReady := by
  intro K _ p _ ι _ _ X ρ hp
  have ha := ad X ρ hp
  obtain ⟨P,Q,_,_,_,hl,hr,_⟩ := ha
  exact ⟨per K ι P _ hl, per K ι Q _ hr, ready X ρ (ad X ρ hp)⟩

end OAI.NumberTheory.Transcendence.Exponential.Transport
