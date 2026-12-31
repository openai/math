module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Listen

/-!
# Thrust estimate through a gate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

variable [PricingAPI]

/-- A bound for gate fees on the step's target operation, given:
* a display into a probe,
* a static sounding,
* small gate fees on the source operation (various static widths).

For a normalized sweeping step this is precisely the kind of
inequality needed in `Transmits` for a particular narrow object. -/
def Force (d : ℕ) (w : Watch) (t : ℚ) (k : ℝ) : Prop :=
  ∀ {X : Dial} {s : Sonar d X} {y : ℚ}
    {A B : (axle d X.C).Obj} {β : A ⟶ B} {p f e h : ℝ}
    {g : Gate X} {η a : ℝ},
    s.TruePrice → Sounding s w t y β p f e h →
    0 ≤ η → g.Fits (w.spot d t) η →
    (∀ x : ℚ, |(x:ℝ)| ≤ 1 → g.fee ((tap d X.C x).obj A) ≤ a) →
    g.fee ((tap d X.C t).obj B) ≤ k * (e + η*h + a)

/-- A uniform choice of bound depending only on d, watch and label.
Doesn't depend on aperture. -/
class ForceAPI : Prop where
  uniform (d : ℕ) (w : Watch) (t : ℚ) :
    ∃ k, 0 < k ∧ Force d w t k

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
