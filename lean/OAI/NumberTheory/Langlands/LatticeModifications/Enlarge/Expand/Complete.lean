module

public import Mathlib.Topology.MetricSpace.Isometry
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand.Mount
public import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.BatchStorage
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Entries and rank completion

In a length-complete active category, supported arrows are complete.
Applicable in particular after taking a step with a countably incomplete
ultrafilter (`LengthComplete` even there, i.e. including predicates;
see `ULPlan.Complete`).

Since promotion is isometric, in such an enlargement one has at least
all arrows of the original region **and their metric completion**.
Not asserting a minimality statement or a construction of an enlargement
by completion itself.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand

open scoped Ac

variable {N : Ac} [Tensor N] {S : Store} (W : Stock N S) (X Y : N)

theorem move_rk (m) (f : W.arr X Y) :
    (len _).rk (W.stored.move m f) = (len _).rk f := by
  have h := W.ctrl.sb_run m (f.push ⊤)
  rw [RawPP.Hom.wireSb_push, RawPP.Hom.wireSb_top, Mor.push_top, Mor.push_top] at h
  exact h

theorem move_isometry (m) : Isometry (W.stored.move m : W.arr X Y → _) := by
  refine Isometry.of_dist_eq fun f g => ?_
  rw [Mor.dist_eq, Mor.dist_eq, ← Stored.move_sub, move_rk]

theorem supports_complete [LengthComplete W.C] (r) :
    IsComplete {f : W.arr X Y | W.stored.Supports r f} := by
  apply IsClosed.isComplete
  simp only [Stored.Supports, Set.ofPred_forall]
  exact isClosed_iInter fun m => isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_eq (move_isometry W X Y m).continuous (move_isometry W X Y n).continuous

variable {W X Y} {T : Store} {V : Stock N T} (M : Hoist W V)

theorem Hoist.isometry :
    Isometry (fun f : W.arr X Y => M.read (M.push.map f)) := by
  refine Isometry.of_dist_eq fun f g => ?_
  rw [Mor.dist_eq, Mor.dist_eq, ← map_sub, ← AF.map_sub]
  change (len _).rk ((M.iso.app X).inv ≫ₐ _ ≫ₐ (M.iso.app Y).hom) = _
  rw [Length.rk_epic_seq _ (M.iso.app X).inv_epic,
    Length.rk_seq_monic _ _ (M.iso.app Y).hom_monic]
  exact M.scales.rk_eq _

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Expand
