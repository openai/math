module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Course
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowPost
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReedOrientation

/-!
Courses for meadow cells
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Ground
variable (G : Ground) {ι : Type} {X Y T : Space G.k}
variable [Fintype ι] [ChartDimAPI G.k] [CourtyardAPI G.k]

omit [ChartDimAPI G.k] in
lemma meadow_pqp_wet : PerfectQP (G.meadow ι) := by
  exact (CourtyardAPI.layout (OpenImm.of_isIso (𝟙 (G.unitFlat ι)))).1.perfection G.p
    |>.of_iso (asIso (G.meadowPerf ι))

variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
  [ChartChow G.k] [ChartChowAPI G.k]
  [G.Basis] [FlatCyclesAPI G.k]

section
omit [ChartDimAPI G.k] [CourtyardAPI G.k]
lemma meadow_wet {a : Y ⟶ G.meadow ι} {f : Y ⟶ X}
    (r : Rect a f) (hx : PerfectQP X) :
    Wet ((G.meadowOp ι).base r) (Fintype.card ι) := by
  have := hx.good
  have sq := AffSpace.isPullback (toPt X) ι
  have b := (Basis.ordinary (G:=G) ι).base sq
  have := b.rep.source
  have o := ((Basis.core_equiv (G:=G) ι).base (G.oval_pb r)).proper
  have := o.rep.source
  refine Wet.of_post o ?_ ((G.meadow_strong ι).degree.base _) (f:=AffSpace.π X _) rfl ?_
  · exact (G.oval_pe r).isHomeomorph.bijective
  · erw [← Op.post_base (G.meadowOp ι) (e:=rfl) (Basis.core_equiv _).proper (Basis.ordinary _).rep sq
      (G.oval_pb r) rfl r,meadow_post,flatOp_base (Basis.ordinary _).flat]
    exact Wet.flat b.flat

lemma chart_wet {c : T ⟶ G.meadow ι} (o : OpenImm c) {v : Y ⟶ T} {f : Y ⟶ X}
    (s : Rect v f) (hx : PerfectQP X) :
    Wet ((G.chartOp ι c).base s) (Fintype.card ι) := by
  have := hx.good
  let r := prod.isPullback (G.meadow ι) X
  obtain ⟨p,u,w⟩ := r.exists_lift (v ≫ c) f rfl
  have t : IsPullback v p c prod.fst := .of_bot (by rw [w]; exact s) u.symm r
  have op := o.base t
  have m := (G.meadow_strong ι).rep
  have := (m.base r).source
  have := op.bsmooth.rep.source
  unfold chartOp
  rw [Op.thenAs_base _ _ m o.bsmooth.rep r t w, flatOp_base o.bsmooth.flat t]
  simpa using (G.meadow_wet r hx).comp (Wet.flat op.bsmooth.flat) w

end

variable [FlatAPI G.k]
lemma chart_course {c : T ⟶ G.meadow ι} (o : OpenImm c) (z : pt G.k ⟶ T) :
    Course (G.chartOp ι c) (Fintype.card ι) := by
  have hy := G.meadow_pqp_wet.openImm o
  have hx : Charted (pt G.k) := (ChartedAPI.PerfectQP_pt G.p).charted
  refine ⟨fun _ _ _ _ _ s h => hy.pullback h hx s,?_,(G.chart_strong o).degree,
    (fun s h => hy.charted.pullback h hx s),?_,(fun s => G.chart_wet o s)⟩
  · exact ZarSurj.fpqc (fun A x => Subsp.localMem_of_mem _ (by exact ⟨z.app x,rfl⟩))
  · intro X Y _ v f s
    let A := (G.unitFlat ι).perfection G.p
    let r := (prod.isPullback X A).flip
    obtain ⟨p,u,w⟩ := r.exists_lift (v ≫ c ≫ G.meadowPerf ι) f rfl
    have t : IsPullback v p (c ≫ G.meadowPerf ι) prod.snd :=
      .of_bot (by rw [w]; exact s) u.symm r
    rw [← w]
    exact (Breeze.of_openImm ((o.comp (OpenImm.of_isIso _)).base t)).comp (.perfect_affine ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground
