module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SectorAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.ForwardCore

/-!
# Sector stages

Through these checkpoints the arithmetics may change twice (twice via
ultralimits). The marker space stays Trial until the very last step.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

/-- Anchor calculus and optics of the input, empirical horizon trial. -/
def Setup : Prop :=
  ∀ {B : Base} [B.Valid] {s : Signal}, s.Valid → s.FiniteSpectrum → HasInput B.P s →
    ∃ (A : Type) (_ : PartialOrder A) (_ : BoundedOrder A)
      (r : Ruler A) (w : Paint r Trial), HasScenes s w ∧ HasGlass s B.P w False

/-- Positive rebase: clearing the optics. -/
def Rebase : Prop :=
  ∀ {B : Base} [B.Valid] {s : Signal}
    {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A} {w : Paint r Trial},
    s.Valid → HasGlass s B.P w False →
      ∃ B' : Base, B'.Valid ∧ HasGlass s B'.P w True

/-- Grade the tape at each layer. -/
def Grade : Prop :=
  ∀ {B : Base} [B.Valid] {s : Signal}
    {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A} {w : Paint r Trial},
    s.Valid → HasGlass s B.P w True → HasLayers s B.P w

/-- Select layers and pass to limit. -/
def Select : Prop :=
  ∀ {B : Base} [B.Valid] {s : Signal}
    {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A} {w : Paint r Trial},
    s.Valid → HasScenes s w → HasLayers s B.P w →
      ∃ B' : Base, B'.Valid ∧ HasFinale s B'.P

/-- Empirical kernel reconstruction (finite rank). -/
def Reconstruct : Prop :=
  ∀ {B : Base} [B.Valid] {s : Signal}, s.Valid → HasFinale s B.P → HasOutput B.P s

theorem assemble (setup : Setup) (rebase : Rebase) (grade : Grade)
    (select : Select) (reconstruct : Reconstruct) : SectorResult := by
  intro B _ s v f h
  obtain ⟨A, _, _, r, w, scenes, glass⟩ := setup v f h
  obtain ⟨B', _, clear⟩ := rebase v glass
  obtain ⟨D, g, final⟩ := select v scenes (grade v clear)
  exact ⟨D, g, reconstruct v final⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
