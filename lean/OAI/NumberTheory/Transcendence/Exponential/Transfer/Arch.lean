module

public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Defs

/-!
# Archimedean transfer (EP), and the diagonal specialization (EI)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Tensor Tensor.Flat Filter
open scoped Classical

/-- Reference accuracy in the congruence version. -/
def Congruent (X : Target) (B g P H₀ : ℝ) (T : X.Index → qbar) : Prop :=
  ∃ Y : X.Index → ℤ, Ticket X B (X.cost + 1) (fun i => Y i) ∧
    (∀ i, (2:ℤ)^⌊P ^ (1/10:ℝ)⌋₊ ∣ Y i - X.Y i) ∧
    (∀ i, |(Y i : ℝ)| ≤ (2:ℝ) ^ H₀) ∧
    ∃ ι : qbar →+* ℂ, Close (H₀ / g^4) (ι ∘ T) (fun i => Y i)

/-- The height and ticket hypotheses on the model T.
We weaken size (in bits) throughout to absolute logarithmic affine height
(in nats); we drop the number field bounds. -/
def Model (X : Target) (B g H ρ Q : ℝ) (T : X.Index → qbar) : Prop :=
  Arith.affineHeight T ≤ H ∧
  (∀ σ : qbar →+* ℂ, Ticket X B (X.cost + 1) (σ ∘ T)) ∧
  Proportion ρ fun σ : qbar →+* ℂ =>
    ∃ U, Ticket X B (X.cost - g) U ∧ Close Q (σ ∘ T) U

/-- EP archimedean transfer (`thm:A2`). The polynomial bounds
may share a common exponent `D`, growing it as necessary.
For good archimedean places of weight `ρ`, we require only embedding
fraction `ρ/2` (count one embedding at each place; no need for tickets
to be conjugation-invariant). -/
def Archimedean : Prop :=
  ∀ (J P g : ℕ → ℝ) (D : ℕ),
    Tendsto J atTop atTop → SuperPoly J P → Tendsto g atTop (nhds 0) →
    ∀ᶠ n in atTop,
      let B := J n ^ D
      B⁻¹ ≤ g n →
      ∀ (H ρ Q : ℝ), P n ≤ H → 0 < ρ → H / g n^4 ≤ ρ*Q →
      ∀ (X : Target), Format X B →
      ∀ (T : X.Index → qbar), Model X B (g n) H (ρ/2) Q T →
      (Direct X (P n) T ∨ ∃ H₀ ∈ Set.Icc (P n) H, Congruent X B (g n) (P n) H₀ T) → False

/-- EI `thm:transfer`, along diagonal sequences (P positive).
Allow any `s` that grows at most like log P, in particular `J^(10⁻⁸)`. -/
def Diagonal : Prop :=
  ∀ (P s : ℕ → ℝ) (D : ℕ) (ρ : ℝ),
    Tendsto P atTop atTop → Tendsto s atTop atTop → 0 < ρ →
    ∀ᶠ n in atTop,
      let L := Real.logb 2 (P n)
      let B := L ^ D
      let g := (s n ^ 52)⁻¹
      let H := s n ^ 5 * (P n * L)
      let Q := s n ^ 300 * (P n * L)
      let H₀ := P n * Real.sqrt L
      s n ≤ L →
      ∀ (X : Target), Format X B →
      ∀ (T : X.Index → qbar), Model X B g H ρ Q T →
      Congruent X B g (P n) H₀ T → False

end OAI.NumberTheory.Transcendence.Exponential.Transfer
