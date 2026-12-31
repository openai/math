module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glimmer.Beam
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Panel.PanelBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Modulation.Schedule
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.Base.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height
public import OAI.NumberTheory.Langlands.ImagSplit

/-!
# Coupon: rebate via arithmetic compensation

Affine-arch price formula plus local pressure reimbursement. For good
data and small clipping error we can find a (bounded grid) offset where
the square-normalized height increase due to winding is within budget.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Filter LinearAlgebra.Langlands.MatrixTape ArithmeticIntersections Probe Pressure

namespace Glimmer

variable {D : Hub} {F : GField} (b : Glimmer D)

/-- One lane profile per label in the mask. -/
def Pattern (a : b.J → Profile F.G) : Prop := by
  classical
  exact ∀ g z, a g z = if z.2 = (F.proj g)⁻¹ then b.dose g z.1.toAdd else 0

variable {R : Arith} [R.Coherent] {b}
  (S : Mixed.Spindle R) (a : b.J → Profile F.G) (P : Panel R b.J)

/-- Height of the pattern wound by f at offset θ. -/
def quote (r θ w : ℝ) (f : ℝ → ℝ) : ℝ :=
  (((S.X w).tensor P.E).height
    (⨆ g, ⨆ t,
      (S.slot w F ((r * (θ + f t)).toNNReal • a g)).tensor ((P.raw g).ge t))).toReal

end Glimmer

/-- Compensation theorem. -/
class Coupon : Prop where
  rebate [Annuli.Pricer]
    {D : Hub} {b : Glimmer D} (valid : b.Valid) {n : ℕ} (hn : 0 < n)
    {mask hue F : GField} (desc : b.Descends mask F n)
    (inc : mask ≤ F) (incl : hue ≤ F) (imag : ImagQuad hue)
    {a : b.J → Profile F.G} (pat : b.Pattern a)
    {E : Base} [E.Regular] [E.R.Full] [E.R.Ambient]
    {S : Mixed.Spindle E.R} (hs : S.Valid E.pal Set.univ 1)
    {P : ℕ → ℕ → Panel E.R b.J}
    (basic : ∀ {M}, 0 < M → (P n M).Basic)
    (tag : ∀ {M}, 0 < M → (P n M).ByTag b.mark n)
    (bound : ∀ {ε}, 0 < ε →
      Bound b.m (b.m.schedule b.ℓ b.k b.sharp ε) (panelCosts E S P)) :
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ R : ℝ in atTop,
      ∃ η : ℝ, 0 < η ∧
      ∀ f, Clip f R η → (Set.range f).Finite →
      ∀ᶠ M in atTop,
      ∀ r : ℝ, 0 < r →
        ∃ mesh : Finset ℝ,
          ∀ᶠ w in atTop, ∃ θ ∈ mesh, R ≤ θ ∧
            Glimmer.quote S a (P n M) r θ w f -
              Glimmer.quote S a (P n M) r θ w 0 ≤ r ^ 2 * (b.budget + ε)

end OAI.NumberTheory.Langlands.GaloisReciprocity
