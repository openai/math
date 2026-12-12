module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Jet
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.Base

/-!
# Flag charts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Groups Exponential.Siegel Matrix

/-- Coordinates in the big affine chart in the Grassmannian. -/
abbrev Flag (g : ℕ) (R : Type) := Matrix (Fin g) (Fin g) R

/-- Jets in the big affine chart. -/
abbrev FlagJet (g : ℕ) (ι : Type) (r : ℕ) := Flag g (Jet ι r)

namespace Flags

variable {g : ℕ} {R : Type} [CommRing R]

/-- Column matrix of the subspace represented by z. -/
def graph (z : Flag g R) : Matrix (Idx g) (Fin g) R :=
  fromRows 1 (-z)

variable [Algebra ℂ R]

def image (a : GL (Idx g) ℂ) (z : Flag g R) : Matrix (Idx g) (Fin g) R :=
  a.val.map (algebraMap ℂ R) * graph z

def top (a : GL (Idx g) ℂ) (z : Flag g R) : Flag g R :=
  (image a z).submatrix Sum.inl id

def bottom (a : GL (Idx g) ℂ) (z : Flag g R) : Flag g R :=
  (image a z).submatrix Sum.inr id

def Admissible (a : GL (Idx g) ℂ) (z : Flag g R) : Prop :=
  IsUnit (top a z)

def act (a : GL (Idx g) ℂ) (z : Flag g R) : Flag g R :=
  -(bottom a z * (top a z)⁻¹)

/-- The orbit of z under H, as seen in the chart specified by a.
Coordinates there are the standard ones after applying a.
Using all k-GL charts covers the whole orbit. -/
def orbit (a : GL (Idx g) ℂ) (H : Subgroup (GL (Idx g) ℂ)) (z : Flag g R) :
    Set (Flag g R) :=
  {y | ∃ h ∈ H, Admissible (a * h) z ∧ act (a * h) z = y}

def Fixes (a : GL (Idx g) ℂ) (z : Flag g R) : Prop :=
  Admissible a z ∧ act a z = z

/-- Elements of M acting trivially on the H-orbit of z. -/
def kernel (M H : Subgroup (GL (Idx g) ℂ)) (z : Flag g R) :
    Set (GL (Idx g) ℂ) :=
  {m | m ∈ M ∧ ∀ h ∈ H, Fixes (h⁻¹ * m * h) z}

end Flags
end OAI.NumberTheory.Transcendence.MixedTate.Jets
