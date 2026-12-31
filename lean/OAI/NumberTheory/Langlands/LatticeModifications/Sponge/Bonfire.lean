module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Banked
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait

/-!
# A wide ray with banked physical gate control

Compact input before choosing bare viewers. The scalar multiple width
may vary over rationals going to infinity.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Stereo Filter

variable {I : Type} {M : Machine I} {p : Lamps M} [Serre.Available.{0}]
variable {Z : Type} [GeneralizedBooleanAlgebra Z] {t : Twin}

def Bonfire (s : Station I) (r : Recipe s.U p Z) (σ : Strait t)
    (area : Z → ℝ) (κ : ℝ) : Prop :=
  ∃ x y : Qty, σ.left.Wide x ∧ σ.right.Wide y ∧
    (∀ i ∈ t.fx, 0 < x i) ∧
    ∀ᶠ v : ℚ in atTop, Banked s r area κ {t.x} {t.y} (v • x) y

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
