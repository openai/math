module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Transport
import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Gluing

/-!
# Direct sums of measured arcs

The sum of the composites of block projections with their inclusions is the identity. Applying
the gluing lemma to the induced maps on labels transfers the boundary relation from the
individual arcs to their direct sum.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem

open Calibration MovingFlags DiskDiagram Growth Variation Slices Matrix

variable [StateSpace.Facts]
variable {p : Plan} {N : ℕ} {δ : ℝ} (s : MeasurementSystem p N δ)
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

private lemma resolve (k : ℕ) (t : s.wire (I × D) k) :
    ∑ d : D, s.dualMap (project I d) k (s.dualMap (Slices.inject I d) k t) = t := by
  let f : Matrix (I × D) (I × D) ℤ →+ s.wire _ k := {
    toFun := fun M => s.dualMap M k t
    map_zero' := ComplexDigits.iAct_zero ..
    map_add' := fun _ _ => ComplexDigits.iAct_add .. }
  calc
    _ = f (∑ d : D, Slices.inject I d * project I d) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      exact ((congrArg (fun M => ComplexDigits.iAct _ M t) (transpose_mul ..)).trans
        (ComplexDigits.iAct_mul ..)).symm
    _ = t := by
      rw [Slices.total]
      exact (congrArg (fun M => ComplexDigits.iAct _ M t) transpose_one).trans (ComplexDigits.iAct_one ..)

abbrev stack (A : D → s.Transport I) : s.Transport (I × D) :=
  fun v i => glBlockDiagonal (fun d => A d v i)

lemma early_stack {G : D → Frame I ℂ} {a : D → Arc I}
    {H : Frame (I × D) ℂ} {b : Arc (I × D)} {A : D → s.Transport I}
    (r : Ready N H b)
    (hg : Pieces H G)
    (ha : ∀ z, Pieces (b.atPt z) (fun d => (a d).atPt z))
    (he : ∀ d, s.Early (A d) (G d) (a d)) :
    s.Early (s.stack A) H b := by
  have rt (x) := r.tame (K := s.K) (S := s.S) (s.punct x).tends
  have rg (d x) := (r.slice hg ha d).tame (K := s.K) (S := s.S) (s.punct x).tends
  refine reassemble s.pp.boundary _ _ 0 ?_
    (fun _ => s.wire I) _ he
    (fun d => s.dualMap (Slices.inject I d)) ?_
    (fun d => s.dualMap (project I d)) ?_ s.resolve
  · exact fun x => (s.band_display _ _ (rt x)).lower
  · exact fun d x => s.arrow _
      (fun v => .of_forall fun i => tx_inject (fun j => A j v i) d)
      (rg d x) (rt x) (inject_alongArc hg ha _ d)
  · exact fun d x => s.arrow _
      (fun v => .of_forall fun i => tx_project (fun j => A j v i) d)
      (rt x) (rg d x) (project_alongArc hg ha _ d)

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.MeasurementSystem
