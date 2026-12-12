module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ThetaMatrix
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.LatticeHoles

/-!
# Matrix surgery

Specification used in proof of *Arithmetic estimates* Lemma F.19. Qualitative picture:
in the cloud of controlled matrices, there are certain right factors
that cost little thermally. We can get from the theta gate to a disk
of clouds to slide permutations (translations coming from exits),
using such right factors.

The precise factors are listed in `Factor`, and the content here is that
such a path exists, with stated price control, for arbitrary voyages
with sufficiently large outer truncation.
-/

@[expose] public section

noncomputable section

open Metric Filter Set
open scoped Matrix MatrixGroups Topology UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open OAI.Analysis.Harmonic MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise

namespace Level

variable (l : Level)

/-- Translation by `-n(f)`, giving the paper's knot in coordinates `a+n(f)`. -/
def slide (n : l.F → Plane ℤ) : l.Cloud := fun f => perm (l.addA (-(n f)))

/-- Permitted right multipliers for surgery; `p` here denotes momentum as in the paper. -/
inductive Factor (k C price : ℝ) : l.Cloud → Prop
  | hot (A) (bound : Bill A ((price*k)^2)) :
      Factor k C price (fun _ => A)
  | diag (d : l.F → Bool → ℂ) (ne : ∀ f j, d f j ≠ 0)
      (bound : ∀ j, (𝔼 f, (Real.log ‖d f j‖)^2) ≤ (price*k)^2) :
      Factor k C price (fun f => Matrix.diagonal
        (fun (p,j) => if p = 0 then 1 else d f j))
  | shear (i j : Bool) (ne : i ≠ j) (c : l.A → ℂ) (a : l.F → ℂ)
      (unit : ∀ p, ‖c p‖ ≤ 1)
      (bound : Tab (fun f => Matrix.transvection i j (a f)) ((price*k)^2)) :
      Factor k C price (fun f => ctrl
        (fun p => Matrix.transvection i j (c p * a f)))

  | tiny (g : l.A → ℂ → Mat Bool)
      (holo : ∀ p, DifferentiableOn ℂ (g p) (ball 0 C⁻¹))
      (zero : ∀ p, g p 0 = 1)
      (det : ∀ p z, z ∈ ball 0 C⁻¹ → (g p z).det = 1)
      (bound : ∀ p z, z ∈ ball 0 C⁻¹ → ∀ i j, ‖g p z i j‖ ≤ C)
      (δ : l.F → ℂ) (small : ∀ f, ‖δ f‖ ≤ holeRadius 2 k)
      (radius : holeRadius 2 k < C⁻¹) :
      Factor k C price (fun f => ctrl (fun p => g p (δ f)))
  | anarch (A : l.Cloud) (bound : Tab A ((price*k)^2))
      (high : Real.sqrt (Real.log l.M) ≤ price) :
      Factor k C price A

def Morph (k C price : ℝ) (A B : l.Cloud) : Prop :=
  1 ≤ price ∧ IsUnit A ∧ ∃ L : List l.Cloud,
    L.length ≤ C ∧ (∀ g ∈ L, IsUnit g ∧ l.Factor k C price g) ∧ B = A * L.prod

end Level

local notation "𝔻" => ball (0:ℂ) 1

class ThetaModification : Prop where
  ready (K : Set ℍ) (hK : IsCompact K)
      (β : Plane ℝ) (hβ : (2:ℝ) • β ∉ range inc) :
    ∃ C, 1 ≤ C ∧
      ∀ᶠ k in atTop, ∀ l : Level, ∀ᶠ R in atTop, ∀ τ ∈ K, ∀ (b : Frame) (w : l.Half)
        (v : Voyage τ β k R (l.starts b τ)),
      ∃ (u : ℂ → l.Cloud) (a : Circle → l.Cloud)
          (s : Set l.Cloud) (p : Circle → ℝ),
        DifferentiableOn ℂ u 𝔻 ∧ Trace u a ∧
        IsCompact s ∧ MapsTo u 𝔻 s ∧ (range a ⊆ s) ∧ (∀ g ∈ s, IsUnit g) ∧
        Integrable p OAI.Analysis.Harmonic.circleMeasure ∧ (∫ ζ, p ζ ∂OAI.Analysis.Harmonic.circleMeasure) ≤ C ∧
        l.Morph k C C (l.gate b w τ) (u 0) ∧
        ∀ ζ, l.Morph k C (p ζ) (l.slide (v.knot ζ)) (a ζ)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
