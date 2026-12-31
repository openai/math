module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Target

/-!
# Read relations for graded transmission
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open ArithmeticIntersections Mixed
open scoped Ac

namespace Target

variable {I : Type} {A : I → Base} {V : ∀ i, View (A i)} {B : Base} (Y : Target V B)

/-- Read a physical generic cut into final. Only visible grades. -/
@[instance_reducible]
def DryRead (w) (x : ∀ i, (V i).Cut w) (z : Y.Cut w) : Prop :=
  (Y.span w).Visible (Y.gut w x) ∧ (Y.span w).send (Y.gut w x) = z

/-- Read a physical window cut into final. Always. -/
@[instance_reducible]
def WetRead (w p a b) (x : ∀ i, (V i).Win w p a b) (z : Y.Win w p a b) : Prop :=
  Y.wet w p a b x = z

variable {Y} {w : ℝ} {x x' : ∀ i, (V i).Cut w} {z z' : Y.Cut w}

theorem DryRead.visible (h : Y.DryRead w x z) :
    (Y.span w).Visible (Y.gut w x) := h.1

theorem DryRead.send (h : Y.DryRead w x z) :
    (Y.span w).send (Y.gut w x) = z := h.2

theorem DryRead.exists_of_visible (h : (Y.span w).Visible (Y.gut w x)) :
    ∃ z, Y.DryRead w x z :=
  ⟨_, h, rfl⟩

theorem DryRead.unique (h : Y.DryRead w x z) (h' : Y.DryRead w x z') :
    z = z' :=
  h.send.symm.trans h'.send

theorem DryRead.rk (h : Y.DryRead w x z) : rk z = rk (Y.gut w x) := by
  rw [← h.send, h.visible.rk]

theorem DryRead.le_iff (h : Y.DryRead w x z) (h' : Y.DryRead w x' z') :
    z ≤ z' ↔ Y.gut w x ≤ Y.gut w x' := by
  rw [← h.send, ← h'.send, h.visible.le_iff h'.visible]

theorem DryRead.rdist (h : Y.DryRead w x z) (h' : Y.DryRead w x' z') :
    rdist z z' = rdist (Y.gut w x) (Y.gut w x') := by
  rw [← h.send, ← h'.send, h.visible.rdist h'.visible]

end Target

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
