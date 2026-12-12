module

public import OAI.NumberTheory.Transcendence.Exponential.Probe.Packet
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Spec
public import Mathlib.NumberTheory.Padics.PadicNumbers

/-!
# Packet obstruction interface

A polynomial-size displacement model with the given capacity imbalance is impossible
if packets and their covariances to a path drive are available at all primes in a
certain range admitting p-adic embeddings of a fixed number field (the range and
scale fixed before the model).

In the proof, split primes are combined to build finite probes reference-surjective
but often masked. The contradiction then runs through the lift and circuit.

This is a technical assembly node, not a targeted transcendence statement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

open Filter Arith

/-- Availability condition at one prime, given a carrier seed `S` and a
subgroup `Γ` fixing `S.F`. No joint-distribution condition across primes. -/
def Admits {B : Board} (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F)
    (q : ℕ) [NeZero q] (C f : ℕ) : Prop :=
  (∃ κ : (ZMod q)ˣ, S.Activates κ) ∧
  ∃ P : B.Packet q Γ, P.F.card = f ∧
    (∀ x, Often (C : ℝ)⁻¹ fun σ => ∃ h : σ ∈ Γ, P.Good ⟨σ, h⟩ x) ∧
    ∀ σ : Γ, ∃ τ : (ZMod q)ˣ, ∀ x,
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.d 1 x) (P.d σ x) ∧
      S.Rel ⟨σ.1, hF σ.2⟩ τ none (P.b 1 x) (P.b σ x)

def NoPacket : Prop :=
  ∀ (E : IntermediateField ℚ ℂ) [NumberField E] (C : ℕ),
    ∃ᶠ s : ℕ in atTop,
      ∀ (B : Board), B.s = s → ∀ e d d', B.Model C e d d' →
      ∀ (S : Lift.Seed B) (Γ : Subgroup GQ) (hF : Γ ≤ GK S.F), Γ ≤ GK S.K →
      (∀ p : Nat.Primes, Real.log (p : ℕ) ∈ Set.Icc (s : ℝ) (2 * s) →
        (E →+* ℚ_[p]) → Admits S Γ hF p C (e * d')) → False

end OAI.NumberTheory.Transcendence.Exponential.Probe
