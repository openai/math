module
public import OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram.Calibration
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.PushPull

/-!
# Diagram instructions along reference maps
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram

open StateSpace Growth

variable [StateSpace.Facts] {ι J : Type} {R : DiagramScale ι J} {X Y : Wire R}

namespace PP

variable {P : Type} {slot : P → J} (g : PP R P slot) {x : X.States slot} {y : Y.States slot}

theorem relabel (hx : g.Related X x) (Y : Wire R) (e : ∀ k, X k ≃+ Y k) :
    g.Related Y (fun p => LimitState.relabel (fun i => (e (R.k i)).toEquiv) (x p)) := by
  let K : Wire R := {
    carrier := fun _ => Unit
    narrow := ⟨0, .of_forall (by simp [width])⟩
  }
  let d (k) : X k ≃+ Y k × K k := (e k).trans { toEquiv := allQ _, map_add' := fun _ _ => rfl }
  convert g.gradeQuotient hx Y K d using 1
  funext p
  refine eq_of_forall_le_iff fun a => ?_
  have tile : Tile (fun i => (d (R.k i)).toEquiv) := fun _ => GoodChart.of_addEquiv _
  rw [LimitState.le_relabel (.addEquiv _), LimitState.le_gradeQuotient tile]
  rfl

private def mix {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) : X × Y ≃+ Y × X where
  toEquiv := mixQuot f
  map_add' := by intro _ _; ext <;> simp [add_add_add_comm]

theorem graphQuotient (hx : g.Related X x) (hy : g.Related Y y) (f : ∀ k, X k →+ Y k) :
    g.Related Y (fun p => LimitState.graphQuotient (fun i => f (R.k i)) (x p) (y p)) := by
  simp only [LimitState.graphQuotient_def]
  exact g.gradeQuotient (g.relabel (g.pack hx hy) (Y.prod X) (fun k => mix (f k))) Y X (fun _ => .refl _)

theorem graphKernel (hx : g.Related X x) (hy : g.Related Y y) (f : ∀ k, X k →+ Y k) :
    g.Related X (fun p => LimitState.graphKernel (fun i => f (R.k i)) (x p) (y p)) := by
  simp only [LimitState.graphKernel_def]
  exact g.gradeKernel (g.relabel (g.pack hx hy) (Y.prod X) (fun k => mix (f k))) Y X (fun _ => .refl _)

theorem forward (hx : g.Related X x) (Y : Wire R) (f : ∀ k, X k →+ Y k) (u : ℝ) :
    g.Related Y (fun p => LimitState.forward (fun i => f (R.k i)) u (x p)) := by
  simp only [LimitState.forward_def]
  exact g.graphQuotient hx (g.anchor Y u) f

theorem back (hy : g.Related Y y) (X : Wire R) (f : ∀ k, X k →+ Y k) (l : ℝ) :
    g.Related X (fun p => LimitState.back (fun i => f (R.k i)) l (y p)) := by
  simp only [LimitState.back_def]
  exact g.graphKernel (g.anchor X l) hy f

end PP

namespace Center
variable (g : Center R) {x : X.States id} {y : Y.States id}
  (hx : g.Related X x) (hy : g.Related Y y) (f : ∀ k, X k →+ Y k) (j j' : J)
include hx hy

theorem defect_eq :
    LimitState.defect (fun i => f (R.k i)) (x j) (y j) = LimitState.defect (fun i => f (R.k i)) (x j') (y j') := by
  rw [LimitState.defect_via_graphQuotient, LimitState.defect_via_graphQuotient]
  · exact g.D_eq hy (g.graphQuotient hx hy f) j j'
  all_goals exact .of_additive (fun _ => map_add _)

theorem map_iff :
    LimitState.Map (fun i => f (R.k i)) (x j) (y j) ↔ LimitState.Map (fun i => f (R.k i)) (x j') (y j') := by
  rw [LimitState.map_iff, LimitState.map_iff, g.defect_eq hx hy f j j']
  all_goals exact .of_additive (fun _ => map_add _)

end Center

end OAI.NumberTheory.Transcendence.Schanuel.DiskDiagram
