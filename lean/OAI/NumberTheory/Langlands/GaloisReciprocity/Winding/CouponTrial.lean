module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Coupon
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Mesh
public import OAI.NumberTheory.Langlands.Prism.Prism

/-!
# Displaying coupons, up to arbitrarily small error

Local-disk trial criterion. On a strip of height H, the strip of the join
of the old pieces almost displays the new coupons. The coupon
valuation is based on *old* ages only, with an error linear in age
increase.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open Combinatorics.Langlands

open ArithmeticIntersections Price

variable {R : Arith} [R.Coherent] {K : GField} {b : ℝ}
    {Z : Type} [Lattice Z] [Ranked Z] [BT Z] {p : Z}

def CouponTrial (X Y : R.Bundle) (P : Profile K.G → X.Cut)
    (M : K.G → Score2 Y.Cut) (Q : Prism (X.tensor Y).Cut p)
    (k : K.G → ℝ) (w L : ℝ) (I : FBand b) (a : K.G → ℝ) : Prop :=
  ∀ i, ∃ D : ℝ, 0 ≤ D ∧
    ∀ ⦃f g⦄, Eligible I w L a f → Eligible I w L a g → Bump i f g →
      ∀ δ, (∀ t, g i t - f i t ≤ δ) →
      ∀ ε > (0:ℝ), ∀ᶠ J in mesh I,
        let v := payout J k f i (D * δ)
        ∃ H : ℝ, 0 < H ∧ (∀ t, v t ≤ H) ∧
          ∃ z, gap z (Q.strip 0 H (⨆ j, pieces X Y P J f M j)) ≤
              ε * (tile J / Nat.card K.G) ∧
            ∀ t, 0 < t → t ≤ H →
              Q.strip 0 t (piece X Y P J i (coupon v (g i) t) (M i)) ≤ z

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
