module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Box

/-!
# Box independence interface at a shared vertex

For the proof of P2, §22.5.1. At an interior level the two clipped
images are measured against one another as if their individual
displacements were independent.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open MeasureTheory Set Topology

namespace Box

variable {D : Type} [Group D] [TopologicalSpace D] {I : Type} [Fintype I] {w : I → ℝ} (B : Box D w)

/-- Base cut, cost ≤ t. -/
def level (z : I → ℝ) (t : ℝ) : B.L :=
  B.cube.cut {x | -t ≤ ∑ i, z i * x i}

/-- Clipped image of the base cost flag. -/
def clip (z : I → ℝ) (l : List (Label D I)) (M t : ℝ) : B.L :=
  (B.tests l).img (B.level z t) ⊔ B.level z (t - M)

/-- Interior cost range, clear of both ends along the axis `i`. -/
def inside (w z : I → ℝ) (i : I) (M : ℝ) : Set ℝ :=
  Ioo ((∑ j, z j * w j) - z i * w i + M) (z i * w i)

/-- Volume units per cost unit at an interior level. -/
def units (z : I → ℝ) (i : I) : ℝ :=
  rk (⊤ : B.L) / (z i * w i)

/-- Displacement from a clipped image to the base flag,
measured by (reflected) calls. -/
structure ClipLaw (z : I → ℝ) (i : I) (M : ℝ) (l : List (Label D I)) (μ : Measure ℝ) :
    Prop where
  prob : IsProbabilityMeasure μ
  ae : ∀ᵐ x ∂μ, x ∈ Icc 0 M
  call : ∀ t ∈ inside w z i M, ∀ s ∈ inside w z i M,
    gap (B.clip z l M t) (B.level z s) = B.units z i * ∫ x, max (t - s - x) 0 ∂μ

/-- Finite-box independence hypothesis at all ordinary positive prices. -/
def Glue : Prop :=
  ∀ (z : I → ℝ), (∀ j, 0 < z j) → ∀ (i : I) (M : ℝ), 0 ≤ M →
    ∀ (S T : Set I), S ∩ T ⊆ {i} →
    ∀ (l r : List (Label D I)),
      (∀ p ∈ l, p.i ∈ S ∧ p.j ∈ S ∧ p.i ≠ p.j) →
      (∀ p ∈ r, p.i ∈ T ∧ p.j ∈ T ∧ p.i ≠ p.j) →
    ∃ μ ν, B.ClipLaw z i M l μ ∧ B.ClipLaw z i M r ν ∧
      ∀ t ∈ inside w z i M, ∀ s ∈ inside w z i M,
        gap (B.clip z l M t) (B.clip z r M s) =
          B.units z i * ∫ x, ∫ y, max (t - s - (x - y)) 0 ∂ν ∂μ

end Box
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
