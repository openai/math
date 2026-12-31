module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealField
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.RadialAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Adaptive
public import OAI.NumberTheory.Langlands.SU2.Poisson

/-!
# Archimedean orbit law (statement)

Groups are gauges, states are represented by group elements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set

def Potential (f : ℝ → SU2 → ℝ) (μ : Mean SU2) : Prop :=
  ∀ t, 0 < t → ∀ x, f t x = μ.expect (fun a => SU2.poisson (Real.exp (-t/2)) (a⁻¹*x))

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D]
  [Setup D] [AtInfinity D]
variable {G : Type} [Group G] [TopologicalSpace G]

/-- Adjusted kernel at states x y and angle l, evaluated on g = y⁻¹ x.
For positive t only; this is time −t in manuscript, our phase c runs
backward relative to manuscript. At the opposite time use transposition. -/
def ray (F : RealField D G) (c : ℝ → G) (l : kerTime D) (t : ℝ) (g : G) :=
  F.tap g (c t) (addr t l)

def OrbitLaw (F : RealField D G) (c : ℝ → G) : Prop :=
  (∀ t, 0 < t → ∀ l g, ray F c l t g = ray F c l⁻¹ t g⁻¹) ∧
  ∀ x : G, ∃ (a : SU2 →ₜ* G) (η : kerTime D × G → Mean SU2),
    (∀ g ∈ connectedComponent (1:G), ∀ s, g * a s * g⁻¹ ∈ range a) ∧
    (∃ s, F.cost (a s * x) x 1 ≠ 0) ∧ Continuous η ∧
    ∀ l y μ, Potential (fun t s => ray F c l t (y⁻¹ * (a s * x))) μ ↔ μ = η (l,y)

/-- Abstract orbit law in the context of a real slit experiment.
For any real field model and radial phase (which exist). -/
def OrbitTheorem : Prop :=
  ∀ {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    [AtInfinity D] (E : Experiments D), E.Ordinary → E.Adaptive →
    ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] (F : RealField D G),
    F.kernel.Presents E → (∀ x, F.kernel.S 1 1 x x = lam.restrict off) →
    ∀ (c : ℝ → G) (d : UDual G → ℝ), Kernel.Phase c →
    (F.kernel.twist c).Radial d → OrbitLaw F c

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
