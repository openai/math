module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Source
public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineProper
public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.PairSpec
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.ClosedPair
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient

/-! # Reduction from reachability -/

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MumfordTate.FrameRule
open Groups Cell TopAffine

variable [Frames.Existence]
  {K : IntermediateField ℚ ℂ} {I : Type*} {R : FrameRule K I} {t : RSys K I Unit}
  (hR : R.Natural) (ht : R.ReadsTate t (algebraMap ℚ ℂ))

include hR ht

lemma affine_source (reach : AllReachable) :
    R.Geometric ≤ R.AffineSource t := by
  intro n _ _ X hx
  obtain ⟨_, V, Y, hread, hv, hxy⟩ := hR.readable _ _ _ _ hx
  obtain ⟨_, i, a, A, ha, m, _, _, b, hb⟩ := reach _ _ _ _ hv
  let r := Frames.ofB b
  exact ⟨A, i, a, ha.smooth, ha.affine, FI.of m, r,
    hxy.trans (hb.of_reads hread ((hR.reads .rat r).tateTwist ht a))⟩

lemma proper_source [Cube.BettiPair] (reach : ReachableProper) :
    R.Geometric ≤ R.ProperSource t := by
  intro n _ _ X hx
  obtain ⟨_, V, Y, hread, hv, hxy⟩ := hR.readable _ _ _ _ hx
  obtain ⟨A, _, i, a, -, ha⟩ := reach V hv
  let f := A.bar.closedImm (iInf A.D)
  have hf : SFT.TruePair f A.j :=
    ⟨inferInstance, inferInstance, by
      unfold f
      rw [SFT.closedImm_hom, Scheme.IdealSheafData.range_subschemeι]
      ext x
      rw [Set.mem_compl_iff, A.range]
      exact not_exists.symm.trans
        (not_congr (Scheme.IdealSheafData.mem_support_iInf A.D x).symm)⟩
  let r := (pair f).frames (algebraMap ℚ ℂ) i
  have hx' : X.Subquotient ((R.obj r).tateTwist t a) :=
    hxy.trans ((ha f hf r.b).of_reads hread ((hR.reads .rat r).tateTwist ht a))
  let := Fintype.ofFinite A.Label
  obtain ⟨B, g, hb, hg⟩ := Cube.IsClosedCube.resolve A.bar A.D A.snc inferInstance
  obtain ⟨m, ⟨s⟩⟩ := B.exists_frames (algebraMap ℚ ℂ) i
  refine ⟨B, i, a, hb, FI.of (Fin m), s, hx'.trans (.tateTwist _ ?_ _)⟩
  exact .of_mono (hR.pull .rat g r s) ((LinearMap.injective_toMatrixOver_mulVec ..).mpr
    (hg _ ℚ i).1)

omit hR ht

theorem Reduction.assemblyStep [Cube.BettiPair] :
    AllReachable → ReachableProper → Reduction := fun reach proper =>
  ⟨fun hR ht =>
    ⟨fun hx => affine_source hR ht reach _ _ _ _ hx,
     fun hx => proper_source hR ht proper _ _ _ _ hx⟩⟩

end OAI.NumberTheory.Transcendence.MumfordTate.FrameRule
