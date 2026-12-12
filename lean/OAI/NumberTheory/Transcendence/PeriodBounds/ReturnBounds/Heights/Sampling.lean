module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Coordinates

/-!
# Low-cost sample points

Sets in real affine space defined by sign conditions (or Boolean
combinations of these; in fact we don't have to count them at all).
Polynomial growth of the cost bound in fixed dimension.

This builds on the proof of the return bounds.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Bit

open MvPolynomial SignType

def Table {ι : Type} (q : ℝ) (S : Set (ι → ℝ)) : Prop :=
  ∀ x ∈ S, ∀ y : ι → ℝ,
    (∀ P : MvPolynomial ι ℂ, LowPoly q P →
      sign (eval (fun i => (y i : ℂ)) P).re = sign (eval (fun i => (x i : ℂ)) P).re ∧
      sign (eval (fun i => (y i : ℂ)) P).im = sign (eval (fun i => (x i : ℂ)) P).im) → y ∈ S

def Sampling : Prop :=
  ∀ (ι : Type) [Fintype ι], ∃ N : ℕ, ∀ q : ℝ, Nat.card ι + (4:ℝ) ≤ q →
    ∀ S : Set (ι → ℝ), Table q S →
      ∀ x ∈ S, ∃ y ∈ connectedComponentIn S x, Low (q^N) (fun i => (y i : ℂ))

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.Bit
