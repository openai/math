module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Arctic
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LiftAction
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.NumberTheory.Langlands.MorMetric
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActContinuous
import OAI.NumberTheory.Langlands.ArrowBasic

/-!
# Action and completeness on horizontal endomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open Shadow Recovery Sample ArithmeticIntersections Arith
open Set Filter _root_.Topology
open scoped Ac Classical

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

variable (L : T.Level)
variable {X Y Z : B.R.NG}

/-- A completed horizontal arrow, via lifting. -/
def Snow (f : Mor X Y) : Prop := f ∈ range L.liftArrow

variable {L}

/-- Graph of the action on horizontal arrows. -/
def Drift (L : T.Level) (z : L.Z) (f g : Mor X Y) : Prop :=
  L.Snow f ∧ L.arrowTr z f = g

def SnowScale (L : T.Level) : Prop :=
  ∀ {X Y : B.R.NG} {z : L.Z} {f g : Mor X Y}, L.Drift z f g →
  ∀ Z, L.Drift z (f ▷ₐ Z) (g ▷ₐ Z)

theorem Snow.drift {f : Mor X Y} (h : L.Snow f) (z) :
    L.Drift z f (L.arrowTr z f) := ⟨h,rfl⟩

variable {z : L.Z}

theorem Drift.lift (z : L.Z) (i : Mor (L.wire X).gen (L.wire Y).gen) :
    L.Drift z (L.liftArrow i) (L.liftArrow ((L.D.translate false z).arrow i)) :=
  ⟨⟨_,rfl⟩, by rw [arrowTr,L.down_liftArrow]⟩

theorem Drift.via {f g : Mor X Y} (h : L.Drift z f g) :
    ∃ i, L.liftArrow i = f ∧ L.liftArrow ((L.D.translate false z).arrow i) = g := by
  obtain ⟨⟨i,rfl⟩,rfl⟩ := h
  exact ⟨i,rfl,(Drift.lift z i).2.symm⟩

theorem Drift.snow {f g : Mor X Y} (h : L.Drift z f g) : L.Snow g := by
  obtain ⟨_,_,rfl⟩ := h.via
  exact ⟨_,rfl⟩

theorem Drift.seq {f f' : Mor X Y} {g g' : Mor Y Z} (h : L.Drift z f f') (k : L.Drift z g g') :
    L.Drift z (f ≫ₐ g) (f' ≫ₐ g') := by
  obtain ⟨i,rfl,rfl⟩ := h.via
  obtain ⟨j,rfl,rfl⟩ := k.via
  erw [← liftArrow_seq,← liftArrow_seq, ← BasedAddMap.arrow_seq]
  exact Drift.lift ..

theorem Drift.sub {f f' g g' : Mor X Y} (h : L.Drift z f f') (k : L.Drift z g g') :
    L.Drift z (f-g) (f'-g') := by
  obtain ⟨i,rfl,rfl⟩ := h.via
  obtain ⟨j,rfl,rfl⟩ := k.via
  erw [← liftArrow_sub,← liftArrow_sub, ← BasedAddMap.arrow_sub]
  exact Drift.lift ..

section
variable [ResolutionAPI false]

/-- Action via the ambient wire graph. -/
theorem Drift.graph (lift : L.LiftAction) {f g : Mor X Y} (h : L.Drift z f g) :
    L.D.eval z (X := bip (C:=B.R.N) X Y) (B.R.ng.map f).graph = (B.R.ng.map g).graph := by
  obtain ⟨i,rfl,rfl⟩ := h.via
  erw [← liftCut_genGraph, ← liftCut_genGraph, ← lift.liftCut, BasedAddMap.cut_genGraph]

  rfl

end

/-- Ambient graph on the wire sum. -/
def track (f : Mor X Y) : B.R.wires.pred (bip (C:=B.R.N) X Y) := (B.R.ng.map f).graph

theorem track_inj : Function.Injective (track : Mor X Y → _) :=
  fun f g e => show B.R.ng.map f = B.R.ng.map g from Mor.graph_injective e

section
variable [ResolutionAPI false]

theorem snow_iff {f : Mor X Y} :
    L.Snow f ↔ L.D.sub.mem (track f) :=
  L.mem_range_liftArrow_iff f

theorem Drift.track_eq (lift : L.LiftAction) {f g : Mor X Y} (h : L.Drift z f g) :
    track g = L.D.eval z (track f) := (h.graph lift).symm

theorem Snow.tr_one (lift : L.LiftAction) {f : Mor X Y} (h : L.Snow f) :
    L.arrowTr 1 f = f := by
  apply track_inj
  rw [(h.drift 1).track_eq lift, L.D.eval_one (snow_iff.mp h)]

theorem Snow.tr_mul (lift : L.LiftAction) {f : Mor X Y} (h : L.Snow f) (z t : L.Z) :
    L.arrowTr (z*t) f = L.arrowTr t (L.arrowTr z f) := by
  apply track_inj
  rw [(h.drift _).track_eq lift, ((h.drift z).snow.drift t).track_eq lift,
    (h.drift z).track_eq lift,L.D.eval_mul]

omit [ResolutionAPI false] in
private theorem eval_dist {C : Ac.{0}} [Tensor C] {S : WireSys C}
    {G : Type} [Monoid G] {a : S.SubRightAct G} {U : C} {p q : S.pred U}
    (hp : a.sub.mem p) (hq : a.sub.mem q) (g : G) :
    dist (a.eval g p) (a.eval g q) = dist p q := by

  erw [a.eval_of_mem g hp,a.eval_of_mem g hq,a.sub.incl.dist_app,
    (a.action.act g).dist_app]
  rfl

theorem Snow.track_dist (lift : L.LiftAction) {f g : Mor X Y}
    (h : L.Snow f) (k : L.Snow g) (z : L.Z) :
    dist (track (L.arrowTr z f)) (track (L.arrowTr z g)) = dist (track f) (track g) := by
  rw [(h.drift z).track_eq lift, (k.drift z).track_eq lift]
  exact eval_dist (snow_iff.mp h) (snow_iff.mp k) z

theorem Snow.track_cont (lift : L.LiftAction) (cont : L.D.IsContinuous)
    {f : Mor X Y} (h : L.Snow f) :
    Continuous (fun z => track (L.arrowTr z f)) := by
  simp_rw [fun z => (h.drift z).track_eq lift]
  exact cont.eval _
end

private theorem closed_tracks :
    IsClosed (range (track : Mor X Y → _)) := by
  have e : (range (track : Mor X Y → _) :
      Set (Sb (bip (B.R.ng X) (B.R.ng Y)))) = {p | p.IsGraph} := by
    ext p
    exact ⟨by rintro ⟨f,rfl⟩; exact Sb.isGraph_graph _,fun h => h.exists_graph⟩
  erw [e]
  exact Mor.isClosed_isGraph

theorem Snow.limit [ResolutionAPI false] [L.D.sub.sys.Complete] {f : ℕ → Mor X Y}
    (h : ∀ n, L.Snow (f n)) (c : CauchySeq (fun n => track (f n))) :
    ∃ g, L.Snow g ∧ Tendsto (fun n => track (f n)) atTop (𝓝 (track g)) := by
  let s (n : ℕ) : L.D.sub.sys.pred (bip (C:=B.R.N) X Y) := ⟨_,snow_iff.mp (h n)⟩
  have sc : CauchySeq s := by
    rw [Metric.cauchySeq_iff] at c ⊢
    exact c
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete sc
  have hv : Tendsto (fun n => track (f n)) atTop (𝓝 (L.D.sub.incl p)) := by
    rw [Metric.tendsto_nhds] at hp ⊢
    exact hp
  obtain ⟨g,hg⟩ := closed_tracks.mem_of_tendsto hv (.of_forall fun n => mem_range_self (f n))
  exact ⟨g,snow_iff.mpr (hg.symm ▸ L.D.sub.incl_mem p),hg.symm ▸ hv⟩

variable [SecondCountableTopology T.K]

theorem track_metric (L : T.Level) (f g : Mor X Y) :
    dist (track f) (track g) = 2 * L.wires.score.rank (f-g) :=
  (Mor.dist_graph (B.R.ng.map f) (B.R.ng.map g)).trans (by rw [Mor.dist_eq,← AF.map_sub]; rfl)

theorem Snow.rat {f : Mor X Y} (h : L.wires.score.rat f) : L.Snow f := by
  obtain ⟨_,_,rfl⟩ := h
  exact ⟨_,rfl⟩

theorem Drift.clear [L.CoreScores] {f : Mor X Y} (h : L.wires.score.Clear f) :
    L.Drift z f f := ⟨Snow.rat h.rat,L.wires.score.tr_clear _ h⟩

local notation "F" => full (T:=T)

variable [ResolutionAPI false] [TowerCompletionAPI] [B.Valid] [T.Valid]
omit [SecondCountableTopology T.K] in
theorem snow_fixed (lift : (F).LiftAction) (L : T.Level) (f : Mor X Y) :
    L.Snow f ↔ (F).Snow f ∧ ∀ g ∈ L.kernel, (F).arrowTr (1,g) f = f := by
  rw [snow_iff,← L.fix_kernel,T.D.fiber.mem_fix]
  constructor
  · rintro ⟨h,k⟩
    have hs := (snow_iff (L:=F)).mpr h
    refine ⟨hs,fun g hg => track_inj ?_⟩
    rw [(hs.drift _).track_eq lift]
    exact k g hg
  · rintro ⟨h,k⟩
    exact ⟨snow_iff.mp h,fun g hg => ((h.drift (1,g)).track_eq lift).symm.trans
      (congrArg track (k g hg))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
