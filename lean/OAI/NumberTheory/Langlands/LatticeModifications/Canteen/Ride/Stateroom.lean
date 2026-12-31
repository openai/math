module

public import OAI.NumberTheory.Langlands.LatticeModifications.Course
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Rolling a slice with payload -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Wall Lintel Sea

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChartChow R.k] [Good (pt R.k)]
    {S : Shape R} {O : Layer S} [NeZero O.level] {X : Farm O}
    {b : Badge S (baseAlg R.k)} {f : Payload R.k}
    {c : Fork O b} {W : X.Skiff f} {y : O.space (baseAlg R.k)}

namespace Ride

variable (r : Ride c W y)

@[expose] def full := prod.lift r.B.chart (r.B.showM ≫ W.view)

@[expose] def keel := prod.lift r.B.proj (r.B.table ≫ W.view)

lemma pbFull : IsPullback r.B.showM r.full W.pair (prod.map r.p.layer (𝟙 _)) := by
  exact .of_bot r.booth.ambient (prod.hom_ext r.booth.ambient.w rfl) (sq _ _)

lemma pbKeel : IsPullback r.B.cut r.keel r.full (prod.map r.p.cut (𝟙 _)) :=
  .of_bot r.booth.square (prod.hom_ext r.booth.square.w rfl) (sq _ _)

@[expose] def beyond : Set (r.p.E ×ₛ f.space).Pt :=
  ptMap (prod.fst ≫ r.p.layer) ⁻¹' O.generic

lemma beyond_full :
    ptMap (prod.map r.p.layer (𝟙 f.space)) ⁻¹' (ptMap prod.fst ⁻¹' O.generic) = r.beyond := by
  rw [← Set.preimage_comp, ← ptMap_comp']
  rfl

lemma beyond_keel :
    ptMap (prod.map r.p.cut (𝟙 _)) ⁻¹' r.beyond = ptMap prod.fst ⁻¹' r.p.pass := by
  simp only [beyond, Pocket.pass, ← Set.preimage_comp, ← ptMap_comp']
  rfl

variable [ChartDimAPI R.k] [MeadowQP R.toGround] [R.Basis]
  [ChartTopAPI R.k] [FlatAPI R.k] [Slick R.k]
  [BrookeAPI R]

omit [R.Basis] in
lemma eval [Good r.p.E] {V} {v : V ⟶ r.B.U} (hv : Both r.full r.beyond v) :
    ECy.eval (v ≫ r.B.showM) W.current =
      (relay f.op (rfl : (v ≫ r.full) ≫ prod.fst = v ≫ r.B.chart)).eval
      (O.rawClass r.p.layer) := by
  let i := r.p.layer ≫ O.forget
  have a := r.pocket.chart
  have b := rawQP (S := S) (l := O.level)
  have ei := r.valid.layer.etale a
  have fl := (Slick.et_bsmooth a.domain b ei).flat
  have y := r.valid.payload.pqp
  have := a.good
  have := b.good
  have := y.good
  have c := b.prod y
  have d := a.domain.prod y
  have w := d.openImm hv.right
  have := c.good
  have := d.good
  have f' := ei.base (prod.map_fst_pb _ f.space)

  let x := O.totalWaterOp
  change _ = (relay _ _).eval (sea (x.chain (flatOp i)))
  rw [pass _ _ _ hv.right.bsmooth.rep, left x f.op fl,
    ← etPull_comp w d c hv.right.etale f']
  have j : PQPChart (v ≫ r.B.showM) :=
    ⟨w, hv.left.etale.comp (r.booth.chartU r.pocket (liesOver r.valid)).etale⟩
  rw [r.valid.facts.eval j]
  · have e : (v ≫ r.B.showM) ≫ W.coords = (v ≫ r.full) ≫ prod.map i (𝟙 _) :=
      prod.hom_ext (congrArg (fun j => v ≫ j ≫ O.forget) r.booth.ambient.w) rfl
    have := w.good
    rw [e]
    exact climb (crate x f.op) _ (.of_good _)
  · rw [Category.assoc, r.booth.ambient.w]
    change Set.range (ptMap ((v ≫ r.full) ≫ prod.fst ≫ r.p.layer)) ⊆ _
    rintro _ ⟨z, rfl⟩
    rw [ptMap_comp]
    exact hv.range.le ⟨_, rfl⟩

variable [QPFlatAPI R.k] [ChowPointAPI R.k] [RunAPI S]

lemma cabin : Cabin (ptMap prod.fst ⁻¹' r.p.pass) (S.dim + f.dim + 1)
    (sea (crate r.p.source f.op)) r.keel r.z := by
  have y := r.valid.payload
  have op : IsOpen O.generic := (generic_open _).preimage (continuous_ptMap _)
  have t : Lintel.Draft r.p.T (↑(S.dim+1)) r.p.pass := by
    push_cast
    exact ⟨r.pocket.tChart.domain, r.pocket.dim, op.preimage (continuous_ptMap _), r.pocket.hit⟩
  have d : Lintel.Draft (r.p.T ×ₛ f.space) (S.dim + f.dim + 1) (ptMap prod.fst ⁻¹' r.p.pass) := by
    have d := t.pair (.full y.pqp y.dim isOpen_univ dense_univ)
    rw [Set.preimage_univ, Set.inter_univ] at d
    rwa [add_right_comm, ← Nat.cast_one (R := ℤ), ← Nat.cast_add]

  have pr := (r.valid.proper.base r.pbFull).base r.pbKeel
  have i : IsoAbove r.full r.beyond := r.beyond_full ▸ r.valid.iso.base r.pbFull
  obtain ⟨V, v, hv⟩ := Both.mk_open i (op.preimage (continuous_ptMap _))
  let u := pb.snd v r.B.cut
  have s := pb.isPullback v r.B.cut
  have hu : Both r.keel (ptMap prod.fst ⁻¹' r.p.pass) u :=
    r.beyond_keel ▸ hv.base r.pbKeel s
  have h := liesOver r.valid
  have sh : r.B.Short (↑(S.dim+f.dim)) := by push_cast; exact r.short
  have dt := d
  rw [← Nat.cast_add] at dt
  have := r.good
  obtain ⟨g, run⟩ := RunAPI.normalized c.sound.raw c.oriented h r.pocket r.booth W.current
  rw [show O.fdim (S.dim+f.dim) + 1 - S.overhead O.level = S.dim + f.dim + 1 by
    unfold Layer.fdim
    omega] at g
  refine ⟨d, ?_, pr, hu.iso, g, hu.push_eq r.qp d.pqp
    (pr.bproper_of_target d.pqp) d.dim d.hit g ?_ ?_⟩
  · rw [← Nat.cast_add]
    apply Booth.patch r.qp sh u hu.left
    · rw [hu.range_left, ← Set.preimage_comp, ← ptMap_comp', ← r.booth.proj_pass h]
      exact fun _ hz => hz
    · exact d.op.preimage (continuous_ptMap _)
    · rw [← Set.preimage_comp, ← ptMap_comp']
      exact dt.localize hu.right
  · rw [add_right_comm]
    exact depth _ _ r.pocket.source_strong.degree y.degree
  · have := r.pocket.chart.good
    have := t.pqp.good
    have := y.pqp.good
    have ch : PQPChart v := ⟨(r.booth.chartU r.pocket h).domain.openImm hv.left, hv.left.etale⟩
    exact (run _ ch _ u s _ (r.eval hv)).trans
      (pass_act f.op rfl r.p.source (s.paste_vert r.pbKeel)
        (s.paste_vert r.booth.square) rfl hv.right.bsmooth.flat)

end Ride
end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
