module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Transmission
public import OAI.NumberTheory.Langlands.GradeAccess

/-!
# Access interpretations in graded transmission
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

variable {I : Type} {A : I → Base} {V : ∀ i, View (A i)} {B : Base}

namespace Target

variable (Y : Target V B)

/-- Access to generic cuts. `.Read` is defeq `DryRead`. -/
@[instance_reducible]
def dryAccess (w : ℝ) : GradeAccess (fun i => (V i).Cut w) (Y.Cut w) where
  Raw := Y.Raw w
  gut := Y.gut w
  write u z := (Y.span w).Visible u ∧ (Y.span w).send u = z

theorem drySound [B.R.Coherent] (w : ℝ) : (Y.dryAccess w).Sound :=
  ⟨Y.span w, fun _ _ => Iff.rfl⟩

variable [B.R.Complete]

/-- Access to windows. `.Read` is defeq `WetRead`. -/
@[instance_reducible]
def wetAccess (w p a b) :
    GradeAccess (fun i => (V i).Win w p a b) (Y.Win w p a b) :=
  .total (Y.wet w p a b)

theorem wetSound (w p a b) : (Y.wetAccess w p a b).Sound := GradeAccess.total_sound _

end Target

namespace Transmission

variable {U : UFrame I} {S : Source V} {Y : Target V B}
  (h : Transmission U S Y) {w : ℝ}

include h

theorem dryAccess [∀ i, (A i).R.Coherent] [B.R.Coherent] (hw : 0 ≤ w) :
    (Y.dryAccess w).Valid U (S.stair w) (fun i => (V i).c) := by
  obtain ⟨G, he, hs⟩ := h.dryGrade hw
  exact ⟨Y.drySound w, G, hs, he⟩

/-- Validity, with stair given by specialization. -/
theorem wetAccess [∀ i, (A i).R.Complete] [B.R.Complete]
    (hw : 0 ≤ w) (p a b) :
    ∃ f : ∀ i, RankStair (S.n i) ((V i).Win w p a b),
      (Y.wetAccess w p a b).Valid U f (fun i => (V i).c) ∧
      ∀ i j, f i j = (V i).sp w p a b (S.stair w i j) := by
  obtain ⟨G, he, hs⟩ := h.wetGrade hw p a b
  exact ⟨_, ⟨Y.wetSound .., G, rfl, he⟩, hs⟩

end Transmission

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
