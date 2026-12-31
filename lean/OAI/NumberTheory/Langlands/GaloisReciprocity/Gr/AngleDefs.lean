module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Pair

/-!
# Physical endpoint derivative readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open Filter MeasureTheory GaloisReciprocity GaloisReciprocity.Gr
open scoped Topology

variable {I : Type} (U : UFrame I)

/-- First along physical indices, then positive time down to zero.
We include inner convergence at all real times (positive times are what we use). -/
structure RightLimit (f : ℝ → I → ℝ) (r : ℝ) : Prop where
  inner (t) : Tendsto (f t) U.f (𝓝 (limUnder U.f (f t)))
  outer : Tendsto (fun t => limUnder U.f (f t)) (𝓝[>] 0) (𝓝 r)

variable {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [∀ i, CutOK (L i)] (Y D E : ∀ i, Score2 (L i))

def speed : ℝ := limUnder U.f fun i => dist (D i) 0

/-- Physical right derivative reading the pairing of endpoint rays
from the physical base in the tangent cone. -/
def dPair : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t => limUnder U.f fun i =>
    ((Y i + (E i).scale t).pair (D i) - (Y i).pair (D i)) / t

def dDist : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun t => limUnder U.f fun i =>
    Bins.rayDist (Y i) (D i) (E i) t

/-- Tracking tangent readings by bin grading. -/
def Tracks (b : I → Bins) : Prop :=
  Tendsto (fun i => (b i).grDist (Y i) (D i) (E i)) U.f (𝓝 (dDist U Y D E))

/-- Uniform speed bound. -/
def Tame : Prop := ∃ C : ℝ, ∀ᶠ i in U.f, dist (D i) 0 ≤ C

/-- Endpoint tangent reading formulas. -/
structure Angular : Prop where
  pair : RightLimit U
    (fun t i => ((Y i + (E i).scale t).pair (D i) - (Y i).pair (D i)) / t)
    (dPair U Y D E)
  distance : RightLimit U (fun t i => Bins.rayDist (Y i) (D i) (E i) t) (dDist U Y D E)
  dist_sq :
    dDist U Y D E ^ 2 = speed U D ^ 2 + speed U E ^ 2 - 2 * dPair U Y D E

/-- Probability lattices along the physical ultrafilter. -/
def MassOne (U : UFrame I) (L : I → Type)
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] : Prop :=
  ∀ᶠ i in U.f, rk (⊤ : L i) = 1

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
