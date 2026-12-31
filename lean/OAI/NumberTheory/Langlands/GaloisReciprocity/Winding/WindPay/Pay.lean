module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Safe
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Paying
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Markers
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace

/-!
# The winding payment certificate

Statement at one prime evaluation (or one prime aggregate) specified
by its loss and a charge. Parameters supplied as inputs to let this
core statement be used independently of sensor/arithmetic/Jensen
setup.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticGeometry.Langlands

open Lab ArithmeticIntersections

variable {R : Arith} [R.Coherent]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Winding payment at a label field and a prime (aggregate or evaluation),
for a fixed alphabet, exponent and temperature. The charge should be the
Busemann gain from zero to the padded reference on D (sensor for the
given evaluation/prime and data). -/
def WindPay (N : Markers R) (M : ZpMatRep ℓ (AbsGal ℚ) ι)
    (c : ℝ) (p : Nat.Primes) (K : GField) (w : ℝ)
    (X : R.Bundle) (slot : Profile K.G → X.Cut)
    (m : ℕ) (T : ℝ) (D E : ALab finiteKit)
    (loss : (U : R.Bundle) → (K.G → U.Cut) → ℝ)
    (charge : (X.tensor (N.bundle (D.prod E).lab)).Cut → ℝ) : Prop :=
  ∀ {L A}, Safe M c p K m T L D E A →
    Paying X (N.bundle (D.prod E).lab) slot
      (fun β => N.mark (graph D E (A β⁻¹))) loss charge
      (logPrime p) w L

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
