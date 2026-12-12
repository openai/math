module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.MatrixModification
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ArithmeticCorrections

/-!
# Uniformity on compact sets of shifts

Addenda to the specifications, allowing β to vary as well.
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

local notation "𝔻" => ball (0:ℂ) 1

class UniformLatticeExcursions : Prop where
  exists_voyage (K : Set ℍ) (hK : IsCompact K) :
    ∀ᶠ k in atTop, ∀ τ ∈ K, ∀ β : Plane ℝ, ∀ {ι : Type} [Fintype ι] (x : ι → ℂ) (R : ℝ),
      ∃ v : Voyage τ β k R x, v.Common ∧
        ∀ i, (x i ∈ sound τ β k (v.outer i) →
                MapsTo (fun z => v.ship z i) (ball 0 1) (sound τ β k (v.outer i))) ∧
             (x i ∉ sound τ β k (v.outer i) → ∀ z, v.ship z i = x i)
  fair (K : Set ℍ) (hK : IsCompact K) (D : Set (Plane ℝ)) (hD : IsCompact D) (B : ℝ) :
    ∃ C, 1 ≤ C ∧ ∀ k, 1 ≤ k → ∀ {ι : Type} [Fintype ι] (ε : ℝ), 0 < ε →
      ∀ᶠ R in atTop, ∀ τ ∈ K, ∀ β ∈ D, ∀ (x : ι → ℂ), (∀ i, ‖x i‖ ≤ B * Real.sqrt k) →
        ∀ v : Voyage τ β k R x, Fair v C ε

class UniformThetaModification : Prop where
  ready (K : Set ℍ) (hK : IsCompact K)
      (B : Set (Plane ℝ)) (hB : IsCompact B) (hβ : ∀ β ∈ B, (2:ℝ) • β ∉ range inc) :
    ∃ C, 1 ≤ C ∧
      ∀ᶠ k in atTop, ∀ l : Level, ∀ᶠ R in atTop, ∀ τ ∈ K, ∀ β ∈ B, ∀ (b : Frame) (w : l.Half)
        (v : Voyage τ β k R (l.starts b τ)),
      ∃ (u : ℂ → l.Cloud) (a : Circle → l.Cloud)
          (s : Set l.Cloud) (p : Circle → ℝ),
        DifferentiableOn ℂ u 𝔻 ∧ Trace u a ∧
        IsCompact s ∧ MapsTo u 𝔻 s ∧ (range a ⊆ s) ∧ (∀ g ∈ s, IsUnit g) ∧
        Integrable p OAI.Analysis.Harmonic.circleMeasure ∧ (∫ ζ, p ζ ∂OAI.Analysis.Harmonic.circleMeasure) ≤ C ∧
        l.Morph k C C (l.gate b w τ) (u 0) ∧
        ∀ ζ, l.Morph k C (p ζ) (l.slide (v.knot ζ)) (a ζ)

class UniformArithmeticCorrection : Prop where
  ok (K : Set ℍ) (hK : IsCompact K) (B : Set (Plane ℝ)) (hB : IsCompact B) (A : ℝ) :
    ∃ C, 1 ≤ C ∧
      ∀ (l : Level) (k : ℝ), 1 ≤ k → ∀ (P : ℕ), P ∣ l.N → Real.sqrt k ≤ A * P →
      ∀ᶠ R in atTop, ∀ τ ∈ K, ∀ β ∈ B, ∀ (b : Frame) (v : Voyage τ β k R (l.starts b τ)),
        Nonempty (l.Audible b P τ v.knot k C)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
