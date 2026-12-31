module

public import OAI.NumberTheory.Langlands.Stair
public import OAI.NumberTheory.Langlands.Stripe
public import OAI.NumberTheory.Langlands.PagesBasic
public import OAI.ArithmeticGeometry.Langlands.Word.Red
public import OAI.ArithmeticGeometry.Langlands.WordFrame

/-!
# Staircase certificate for stripes over a local field's word

This file defines the statement `StripeStair` used as common input to downstream
geometry. Its universe parameter is for the CAT0 cone.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

universe u

def Stripe.along {Ω κ ι R : Type} [CommRing R] [Finite R] [Finite κ] [Fintype ι]
    (s : Stripe Ω (κ → ι → R)) (dir : StairSide) (r : ι → R) : Reading Ω :=
  match dir with
  | .line => s.line r
  | .col => s.coHyp r

def StripeStair : Prop :=
  ∀ {K Ω κ ι : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [Finite Ω] [Nonempty Ω] [Finite κ] [Fintype ι] [Nonempty ι] {n k : ℕ},
    k ≤ n → ∀ {f : ι → ι → K}, ApproxBasis f k →
    ∀ (s : Stripe Ω (κ → ι → Word K n)) {P Q : Reading Ω},
    P ≤ Q → Q ≤ s.base → ∀ dir : StairSide,
    ∃ d : Stair ι P Q s.base s.full (n * Nat.card ι + 4),
      ∀ (i : ι) (r : ι → K), dist r (f i) ≤ (((resChar K).val : ℝ) ^ (k+1))⁻¹ →
        d.Lands.{u} (s.along dir (Word.redVec n r)).point (d.mask dir i)
          (2 * Nat.card κ * Nat.card ι * Real.log (Nat.card (Word K k)))

end OAI.NumberTheory.Langlands
