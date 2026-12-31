module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mesh
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SurfaceBasic
public import OAI.Analysis.Langlands.Scale

/-! Geometry package shared by P8 forward and inverse. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Analysis.Langlands

open Filter

/-- One workspace: geometry (`Sky`), passive entropy environment, arithmetic surface,
and a mesh. Hypotheses (soundness, mesh budget, prime supply, aperture linkage, etc.)
attached elsewhere as needed by each consumer. -/
structure Geo where
  K : Sky
  S : Static
  F : Surface K S
  C : Pixel K

abbrev Geo.box (g : Geo) (s : Side) (b : Box) : Shape g.K :=
  Pitch.box g.K s b

abbrev Geo.Addr (g : Geo) := g.C.Addr

/-- Hyper geometry has moderate mesh budget. -/
def Frame.Budget {I : Type} {U : UFrame I} (s : Frame U) (g : I → Geo) : Prop :=
  ∃ R : I → ℝ, Moderate s.M (U.cls R) ∧
    ∀ᶠ i in U.f, 1 ≤ R i ∧ (g i).C.Budget (s i) (R i)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
