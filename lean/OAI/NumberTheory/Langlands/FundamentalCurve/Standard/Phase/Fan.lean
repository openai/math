module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Detect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Overtone
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Montage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FormsStableHeight

/-!
# A festival is heard
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open MeasureTheory.Langlands

open Canvas _root_.MeasureTheory

lemma Thin.cell {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    {e : Set G} (h : Thin e) : ThinCell e := by
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨q,V,t,rfl⟩ := h
  refine ⟨haarProb G,inferInstance,inferInstance,inferInstance,
    measure_mono_null (q.proj.continuous.frontier_preimage_subset V) ?_⟩
  change (haarProb G) (q.proj ⁻¹' frontier V) = 0
  rw [(haarProb_preserving q.proj q.proj_surjective).measure_preimage
    isClosed_frontier.measurableSet.nullMeasurableSet]
  exact t.measure_frontier

open Forms

open ArithmeticIntersections Arith Tower
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]
variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

open ED
open scoped InnerProductSpace

namespace Show
variable {T} [Division] [Algebra K0 B.k]
  {s : Stair T} {S : Cof} {y : T.high.height}
  {d : Type} [Fintype d] {D : Diagram d T.low.H.B}
  (U : Show s S y D)
variable [T.low.Running]

abbrev project : twins U.b.B →ₐ[B.k] T.canvas.d.R :=
  (T.high.frame_good.toSound.place U.w).comp U.track

lemma strict (r) : T.low.score.Strict (U.project (r,r)) := by
  change T.low.score.Strict (B.put U.w (KEnd.hom (U.track _)))
  rw [track_diag]
  exact (T.low.frame_good.pres U.w).strict (U.strict_diag r)

lemma comm (r) {e} (h : Thin e) : Commute (U.project (r,r)) (U.dial e) := by
  change Commute (B.put U.w (KEnd.hom (U.track _))) _
  rw [track_diag]
  exact (T.low.frame_good.seq _ _ _).symm.trans
    ((congrArg (B.put U.w) (U.comm_diag h r)).trans (T.low.frame_good.seq _ _ _))

variable [T.high.WindowDepth] [B.R.Spot]
    [Division.Laws] [PencilExtension.{0}] [T.high.Outlook] [B.R.Coherent]
    [Points B.k] [Points.FramesAPI B.k] [Points.FramePull B.k] [T.high.HasToSt] [T.high.Stable]

include U

lemma hearing {L} (cast : Casting T L) (Z) :
    Nonempty (Ear Z L S (T.high.toSt y)) := by
  refine ⟨{
    i := U.l
    u := U.dial
    stock := cast.1.mpr U.stock
    cell := U.m.cell
    reg := cast.2.mpr U.m.shown
    thin := U.m.thin.cell
    R := U.b.B
    x := U.b.x.phi U.m.x
    τ := U.project
    rat := fun r => (T.high.frame_good.pres U.w).rat_iff.mpr (U.rat_track r)
    ok := fun r => Allowed.of_strict (U.strict r)
    strict := fun r => ⟨(U.strict r).rat, fun z => (U.strict r).ok (T.low.arena.inc z.val)⟩
    wire := fun r => ?_
    comm := fun r _ h => U.comm r (cast.2.mp h).thin
    event := ?_
    hit := ?_ }⟩
  · erw [← U.rows]
    exact T.high.frame_good.mem ..
  · change B.put U.w (KEnd.hom (U.track (1,0))) = _
    rw [U.track_on,U.hom_accent]
  · rw [← twin_eq]
    have e := T.high.wireStable.place T.high.frame_good.toSound U.w (R := U.board)
      (ρ := U.track) U.rat_track ((twinFrame U.b.x).phi U.m.x)
    exact (congrArg (inner ℂ (T.high.toSt y)) e).trans_ne U.audible

end Show

variable [Division] [Algebra K0 B.k]
    [T.low.Running] [T.high.WindowDepth] [B.R.Spot]
    [Division.Laws] [PencilExtension.{0}] [T.high.Outlook] [B.R.Coherent]
    [Points B.k] [Points.FramesAPI B.k] [Points.FramePull B.k]
    [T.high.HasToSt] [T.high.Stable] [T.high.StableHeight]
    [HaveDiffuse] [T.low.Stock] [T.low.Outlook]

lemma listens {s : Stair T} (f : Festival s)
    (he : ∀ a, B.R.kEnd (algebraMap K0 B.k a) = B.scalar a)
    {L} (c : Casting T L) (Z) : Listens Z L := by
  intro S y h n
  obtain ⟨v,rfl⟩ := Level.StableHeight.surj (L := T.high) y
  obtain ⟨_,_,_,⟨t⟩⟩ := f.2 S v (by rintro rfl; exact n (map_zero _))
    (fun u e => T.high.toSt_injective ((T.high.stPull_toSt ..).symm.trans (h u e)))
  obtain ⟨w⟩ := production he t
  exact w.hearing c Z

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
