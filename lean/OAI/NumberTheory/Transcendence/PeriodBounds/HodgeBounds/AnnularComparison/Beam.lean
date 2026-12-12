module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Sampling
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Bins

/-!
Hedge for comparisons in *Arithmetic estimates*, Lemma H.4 proof.
 Credits `D.Sampling` (and e.g. comparison in `D.CalibrationTest`);
 project credits apply.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Beam

open Compression OAI.NumberTheory.Transcendence.Schanuel.Circuit Bins Filter _root_.Topology
open scoped Alphabet

universe u
section
variable [Digit] {ι : Type} {m : ValuedScale ι}
  {W : Safe m → Type u} [Wires W] [∀ A, MetricSpace (W A)] [IsometricGates W] [Nice W]
  (E : TemperatureCalibration W) (B : Sites m) {X : Type} [Alphabet X] (P Q : Cuts B.scale X)

structure Rule (p q b l t s : ℝ) : Prop where
  length :
    dist (E.heat (B.row X) b l) (E.sample P b l t) ^ 2 =
      B.v / 2 * ((t - l)^2 * p)
  nested :
    (∀ᶠ i in m.U, Refines (P i).key (Q i).key) →
      dist (E.sample P b l t) (E.sample Q b l t) ^ 2 =
        B.v / 2 * ((t - l)^2 * (p - q))
  independent :
    Tendsto (fun i => error (fun x => ((P i).key x, (Q i).key x))) m.U (𝓝 0) →
      dist (E.sample P b l t) (E.sample Q b l s) ^ 2 =
        B.v / 2 * ((t - l)^2 * p + (s - l)^2 * q)
end

structure Claim : Prop where
  rule :
    ∀ [Digit] {ι : Type} {m : ValuedScale ι}
      {W : Safe m → Type u} [Wires W] [∀ A, MetricSpace (W A)] [IsometricGates W] [Nice W]
      (E : TemperatureCalibration W) (B : Sites m) {X : Type} [Alphabet X]
      (P Q : Cuts B.scale X)
      (p q b l t s : ℝ),
      Rate P p → Rate Q q → b ≤ l → l ≤ t → l ≤ s → Rule E B P Q p q b l t s
  /-- Thus exact corrections apply under asymptotic independence. -/
  for_patch :
    ∀ [Digit] {X Y Z : Type} [Alphabet X] [Alphabet Y] [Alphabet Z]
      (f : X → Y) (g : X → Z),
      error (fun x => (f x, g x)) < 1/2 → Nat.card (Y × Z) ∣ Nat.card X

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Beam
