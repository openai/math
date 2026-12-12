module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopSpec
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Drive

/-! # Paired loop drive: internal interfaces -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

open Loop Curves Filter

def LoopReady : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    {ι : Type} [DecidableEq ι] [Fintype ι] (X : Pair K p ι) ρ,
    X.Looped ρ →
      (∀ i j, X.left.P i j ∈ periodField) ∧
      (∀ i j, X.right.P i j ∈ periodField) ∧ X.Ready ρ

def Loop.Drive : Prop :=
  ∀ {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
    (ρ : qbar →+* ℂ_[p]) {α : Type} [Finite α] [DecidableEq α]
    (d : Letter K α), d.Admissible ρ → ∀ (n : ℕ) (ℓ : Nat.Primes), ℓ.val ≠ p →
      Driveable (ι := Word α n) ρ ℓ (d.pair ρ n) 1 0 0

theorem LoopReady.assemblyStep [CurveTopo] [Curves.Perfect] [IteratedComparison]
    (facts : Facts) (drive : Loop.Drive) : LoopReady := by
  rintro K _ p hp _ _ _ _ ρ (@⟨α, _, _, d, _, h, n⟩)
  have hf := ((facts K α).1 d.c).1
  refine ⟨d.l.compGL_period hf _ (d.a.algebraic_extend _) (d.a.algebraic_extend _),
    d.r.compGL_period hf _ (d.b.algebraic_extend _) (d.b.algebraic_extend _), ?_⟩
  filter_upwards [eventually_cofinite_ne (⟨p,hp.out⟩ : Nat.Primes)] with ℓ hℓ
  refine ⟨_, _, _, _, _, _, _, ?_, fun _ => le_rfl,
    drive _ d h n ℓ (fun h => hℓ (Subtype.ext h))⟩
  constructor <;> simp [imat]

end OAI.NumberTheory.Transcendence.Exponential.Transport
