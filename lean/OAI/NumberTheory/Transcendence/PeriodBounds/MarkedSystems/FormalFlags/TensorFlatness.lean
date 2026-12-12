module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AlgebraicCurvature

/-!
# Flatness in tensor coordinates; Griffiths with one-forms

Calibration of the connection form of a panel, using the frame constructions for iterated periods
tensor syntax. For continuous period matrix, any form fitting the disk
derivative has zero curvature.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

public class TensorFlatnessLaws : Prop where
  flat {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {X : Panel p H n} {ω : Matrix n n Ω[H.A⁄ℚ]} :
    Continuous X.P → X.Fits ω → OAI.NumberTheory.Transcendence.IteratedPeriods.ZeroCurvature ℚ H.A ω

open Matrix

/-- Algebraic transversality, formulated using projectors. For an
input vector in step i (fixed by the projector), its connection is
in step i−1 tensored with forms (the displayed identity explicitly
expresses it in columns of the projector, weighted by the connection
entries). As in the transversality arguments for iterated periods. -/
@[expose] public def Panel.HasTransverseForms {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type}
    [DecidableEq n] [Fintype n] (X : Panel p H n) : Prop :=
  ∀ F : ℤ → Matrix n n H.A, (∀ i, X.Projector i (F i)) →
  ∀ (R : Type) [CommRing R] [Algebra ℚ R] (x : H.A →+* R)
      (i : ℤ) (v : n → R), (F i).map x *ᵥ v = v →
    let u := fun j => KaehlerDifferential.D ℚ R (v j) + ∑ k, v k • forms x (X.conn j k)
    ∀ j, ∑ k, x (F (i - 1) j k) • u k = u j

public class FormTransversality : Prop where
  hasTransverseForms {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {X : Panel p H n} : X.Sound → X.HasTransverseForms

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
