module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.DistanceUnits

/-!
# Gate and sitewise cost syntax
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL
open Filter Topology
open scoped BigOperators

variable {ι : Type} {b : ChargeScale ι} {X : Safe b.arch}
  {S : Safe b.arch → Type*} [Wires S] [∀ X, MetricSpace (S X)]

/-- Validity + raw cost. -/
structure Voucher (x : S X) (g : Tube X) (p : ℝ) : Prop where
  floats : BoundedSurj g
  le : fare x g ≤ p

section

variable {F : ThermalInput} {n : ℕ} {X : Safe F.b.arch} {Q : Type}
  [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- Sitewise action with labels. Lane records the cloud sample, label
of the X register (may vary with sample), and site number. -/
abbrev Lane (F : ThermalInput) (n : ℕ) (X : Safe F.b.arch) :=
  Σ i : F.ι, X i × Site F n i

/-- Raw matrix from the gates per site. -/
def mail : (Lane F n X → ComplexGL Q) →* Tube (X ◇ F.page n Q) where
  toFun g := send F n (fun i x j => g ⟨i,x,j⟩)
  map_one' := map_one _
  map_mul' g h := map_mul _ (fun i x j => g ⟨i,x,j⟩) (fun i x j => h ⟨i,x,j⟩)

variable {S : Safe F.b.arch → Type*} [Wires S] [∀ X, MetricSpace (S X)]

/-- Voucher on a product, in stage n units. -/
abbrev Paid (x : S X) (y : S (F.page n Q)) (g : Lane F n X → ComplexGL Q) (p : ℝ) :=
  Voucher (x ⊠ y) (mail g) (p * F.unit n)

end

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
