module

public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalBundle

/-!
# The geometric input to Theorems B and C: uniform positivity on a dense open

Corresponds to the dense open of [L], §6, restricted to the part used here
(no volume bounds). Applied also to resolutions of individual log-general-type
members of the finite recursion building the maximal open.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen

def DenseOpenStatement (k : Type) [Field k] : Prop :=
  ∀ {X : Scheme} (π : X ⟶ Sp k) [IsProjective π] [IsIntegral X]
    (D : Set X) (_ : SNC π D) (_ : Big (logCanonical π D)) (H : X.Line),
  ∃ (U : Set X), IsOpen U ∧ U.Nonempty ∧
    ∃ n : ℕ, 0 < n ∧
      ∀ {Y : Scheme} (f : Y ⟶ X) [IsProjective (f ≫ π)] [IsIntegral Y] [Nontrivial Y]
        (_ : SNC (f ≫ π) (f ⁻¹' D)) (_ : Big (f.lineMap H)) (_ : (f ⁻¹' U).Nonempty),
      QEff (logCanonical (f ≫ π) (f ⁻¹' D) ^ n / f.lineMap H)

def DenseOpenTheorem : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], DenseOpenStatement k

end OAI.NumberTheory.Vojta.Geometry.DenseOpen
