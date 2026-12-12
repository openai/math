module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.DistanceUnits

/-!
# Regularity of the orbit

Syntax for thermal phase and conditional actions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation CAT ComplexGL
open scoped Matrix.Norms.L2Operator

variable {F : ThermalInput} {n : ℕ}
  {S : Safe F.b.arch → Type*} [Wires S] [∀ X, MetricSpace (S X)]
  {X Q : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Q] [DecidableEq Q] [Nonempty Q]

/-- One-site gate in blocks labelled by X; may vary with cloud index. -/
def array (n : ℕ) (g : F.ι → X → ComplexGL Q) : Tube (F.page n (X × Q)) :=
  wind F n fun i => block (g i)

/-- Fixed conditional. -/
abbrev travel (g : X → ComplexGL Q) (a : S (F.page n (X × Q))) :=
  run (ride F n (block g)) a

/-- State fixed by all conditional one-site unitaries (including variation
with the cloud index). -/
def Tuned (a : S (F.page n (X × Q))) : Prop :=
  ∀ g : F.ι → X → ComplexGL Q, (∀ i x, Uni (g i x)) →
    run (glide (array n g)) a = a

/-- Gate bounds and proximity (L2 op norm). -/
def GateNormBall (B : ℝ) : Set (X → ComplexGL Q) :=
  {g | ∀ x, ‖(g x).val‖ ≤ B ∧ ‖((g x)⁻¹).val‖ ≤ B}

def Near (d : ℝ) (g h : X → ComplexGL Q) : Prop :=
  ∀ x, ‖(g x).val - (h x).val‖ ≤ d

/-- Uniform orbit regularity. -/
structure Modest (A : Set (S (F.page n (X × Q)))) (r : ℝ) : Prop where
  pos : 0 < r
  est {B : ℝ} (h : 1 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g h : F.ι → X → ComplexGL Q),
      (∀ i, g i ∈ GateNormBall B) → (∀ i, h i ∈ GateNormBall B) →
      ∀ d, 0 ≤ d → (∀ i, Near d (g i) (h i)) →
      ∀ a ∈ A, dist (run (glide (array n g)) a) (run (glide (array n h)) a) ≤ C * d ^ r

/-- All translates by a family of conditional gates. -/
def orbit (A : Set (S (F.page n (X × Q)))) (K : Set (X → ComplexGL Q)) :=
  {b | ∃ a ∈ A, ∃ g ∈ K, b = travel g a}

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
