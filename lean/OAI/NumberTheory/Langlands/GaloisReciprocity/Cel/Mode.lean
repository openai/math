module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Lab
public import OAI.NumberTheory.Langlands.UnitaryDualUnit
public import OAI.NumberTheory.Langlands.FourierDefs
public import OAI.Analysis.Langlands.ConvDef

/-!
# Cell modes and displacement coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands MeasureTheory.Langlands

open ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate

variable {L : Lab}


inductive Mode (L : Lab)
  | scalar
  | blank (h : 1 < L.r)
  | wave (X : UDual L.H) (h : X ≠ 1)

/-- Cell convolution (for functions read on `L.G`). -/
abbrev fuse (f g : L.G → ℂ) := mulConv (haarProb L.G) f g

def stamp (X : UDual L.H) (A : X.Mat) : L.G → ℂ :=
  L.r • L.extend (X.poly A) 0

namespace Mode

/-- The indicated function belongs to the mode subspace. -/
def Slot : Mode L → (L.G → ℂ) → Prop
  | scalar, f => ∃ c, f = fun _ => c
  | blank _, f => ∃ c : ℂ, f = c • L.contrast
  | wave X _, f => ∃ A, f = stamp X A

/-- Convolution unit in the mode. -/
def unit : Mode L → (L.G → ℂ)
  | scalar => 1
  | blank _ => L.contrast
  | wave X _ => stamp X 1

/-- On cell functions, projects orthogonally to this mode. -/
def proj (i : Mode L) (f : L.G → ℂ) : L.G → ℂ :=
  fuse f i.unit

/-- Relative trace when both are nonblank; zero otherwise. -/
def relative (X : UDual L.H) (ab : L.G × L.G) : ℂ :=
  if h : ab.1 ∈ L.A ∧ ab.2 ∈ L.A then
    X.char ((L.q ⟨_, h.1⟩)⁻¹ * L.q ⟨_, h.2⟩)
  else 0

def coeff : Mode L → Measure (L.G × L.G) → ℂ
  | scalar, _ => 1
  | blank _, Λ => (∫ ab, L.contrast ab.1 * L.contrast ab.2 ∂Λ) / ((L.r : ℂ) - 1)
  | wave X _, Λ => ((L.r : ℂ) / X.dim) * ∫ ab, relative X ab ∂Λ

def offset : Mode L → ℝ
  | scalar => 1
  | _ => 0

def ofDual (X : UDual L.H) : Mode L :=
  if h : X = 1 then scalar else wave X h

end Mode

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
