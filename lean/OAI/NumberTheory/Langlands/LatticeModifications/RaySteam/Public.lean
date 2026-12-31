module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Pi

/-!
# Transporting probe pairings through compression

In this file a sensor on a product label is a tensor of anchors (points on
the longitude lines through zero), one per row. Their parameters need
not be equal. We want to predict the pairing of a compressed output with
this sensor. Here "pairing" is the formal inner product computed by
polarizing distances from zero, not assumed bilinear.

`Fee` proposes such a prediction, including when the digit input to the
compression is a **single state on the product digit label**, not
required to be a tensor. The messages and marks are still rowwise (we
restrict to messages with the smooth option off). We assume the digit
state satisfies from- and to-anchor shear constraints (`Caps`) as well
as self-shear invariance (`Emits`).

The predicted pairing is the pairing on the digit state at the same
anchor parameters, plus a background term linear in those parameters.
Its error budget is tied to upper bounds on rowwise compression costs
at **arbitrarily short durations**, more precisely bounds assumed on
a punctured right-neighborhood of zero.

This file only defines the specification.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.RaySteam

open Lab EN Compression

variable {I : Type} [Fintype I]

def hBox (I : Type) (T : ℝ) : Set (I → ℝ) :=
  {h | ∀ i, h i ∈ Set.Icc 0 T}

abbrev labels (A : I → ALab finiteKit) : I → Lab finiteKit := fun i => (A i).lab

abbrev sensor (H : Geo finiteKit) {L : Lab finiteKit} {A : I → Lab finiteKit} (p : Parts L A)
    (h : I → ℝ) :=
  tensPi p fun i => anchor H _ (h i)

/-- Precision of the pairing prediction. `ℓ` gives the coefficients
of the background term. On the right we charge the size of the
output and probe, not e.g. sizes in catalyst labels. -/
def Quote {H : Geo finiteKit} (D : I → ALab finiteKit) (M : I → Lab finiteKit)
    (T : ℝ) (B ℓ : I → ℝ) (x : State H (ALab.fpi D).lab) (y : State H (.fpi M)) : Prop :=
  let e := T ^ 2 * ∑ i, B i
  ∀ h ∈ hBox I T,
    let p := sensor H (.fpi M) h
    let d := sensor H (.fpi (labels D)) h
    |pairing y p - pairing x d - ∑ i, h i * ℓ i| ≤
      100000 * √e * (dist y 0 + dist p 0 + √e)

/-- Proposed theorem: a local cap-uniform cost bound in each row,
with linear coefficient `B i`, suffices for `Quote` on the unsmoothed
product, under the displayed hypotheses. The choice of `ℓ` here
uses the explicit calibration formula `backLen`. -/
def Fee : Prop :=
  ∀ {I ι : Type} [Fintype I] [Fintype ι]
    {H : Geo finiteKit} {w : ℝ}
    {M : I → Lab finiteKit} {D : I → ALab finiteKit}
    {m : ∀ i, Msg ι Unit (M i)} {J : ∀ i, Mark ι Unit (D i)}
    {T : ℝ} {B : I → ℝ} {x : State H (ALab.fpi D).lab},
    Good H w → (∀ i, (m i).Valid) → (∀ i, (J i).Valid) →
    (∀ i, (m i).smooth = none) →
    0 < T → (∀ i, 0 ≤ B i) →
    (∃ a : ℝ, 0 < a ∧ ∀ S ∈ Set.Ioc (0 : ℝ) a,
      ∀ i (z : State H (D i).lab), Caps (D i) z 0 S →
        cost (m i) (J i) S z ≤ S * B i) →
    Caps (.fpi D) x 0 T → Emits (.fpi D) x x →
    Quote D M T B (fun i => backLen H w (m i) (J i).J * T * w) x
      (compress (Msg.pi m) (Mark.pi J) T x)

end OAI.NumberTheory.Langlands.LatticeModifications.RaySteam
