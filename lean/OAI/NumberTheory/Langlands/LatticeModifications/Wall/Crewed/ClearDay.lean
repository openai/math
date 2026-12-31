module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Climate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Shoot

/-!
# Component stability for climate links
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Crewed

open Langlands

variable {M : Farm O} {N : Farm P} [ChartDimAPI R.k]

omit [ChartDimAPI R.k] in
lemma t_arr (M : Farm O) : M.gd.tgt ≫ M.t = M.gd.src ≫ M.t := by
  ext A a
  exact M.invariant a

lemma arrow_test (m : M.Climate) : M.Test M.arrow := by
  obtain ⟨chart,o⟩ := m.fresh.toAiry.arr m.charted
  have e : M.arrow.job.nz = ptMap M.arrow.src ⁻¹' M.job.nz :=
    (Job.preimage_nz rfl).symm
  refine ⟨⟨⟨chart, m.normal_arr, e.symm ▸ m.dense.preimage o⟩, t_arr M⟩,
    fun _ => root_map chart o e, ?_⟩
  intro W hw u x h
  obtain ⟨a,ha,hb,-⟩ := m.mirrors hw u x h
  exact ⟨a,ha,hb⟩

lemma climate_good (m : M.Climate) : M.param.Good where
  reduced := m.charted.reduced
  dense := m.dense
  reduced_arr := (arrow_test m).charted.reduced
  dense_arr := (arrow_test m).dense

lemma climate_sees (m : M.Climate) : M.Sees := by
  intro d hd
  rw [m.range]
  exact hd.subset (climate_good m).toRegular

omit [ChartDimAPI R.k] in
lemma arr_center (M : Farm O) (u : M.gd.arr.Pt) :
    ptMap M.gd.src u ∈ M.job.param.sec.zeroSet →
      ptMap M.gd.tgt u ∈ M.job.param.sec.zeroSet := by
  have h : M.arrow.dst ≫ M.job.t = M.arrow.job.t := t_arr M
  have e : ptMap M.arrow.src ⁻¹' M.job.param.sec.zeroSet =
      ptMap M.arrow.dst ⁻¹' M.job.param.sec.zeroSet := by
    apply compl_injective
    change ptMap M.arrow.src ⁻¹' M.job.nz = ptMap M.arrow.dst ⁻¹' M.job.nz
    exact (Job.preimage_nz (X := M.arrow.job) rfl).trans (Job.preimage_nz h).symm
  intro hu
  change u ∈ ptMap M.arrow.dst ⁻¹' M.job.param.sec.zeroSet
  exact e.subset hu

lemma root_stable (m : M.Climate) {x} (hx : M.job.param.RootPoint x)
    (u : M.gd.arr.Pt) : x ≤ ptMap M.gd.src u → x ≤ ptMap M.gd.tgt u := by
  rw [Pt.le_iff, specializes_iff_mem_closure, Pt.le_iff, specializes_iff_mem_closure]
  apply m.fresh.stable_maximal m.charted (arr_center M)
  have := m.charted.quasiSober
  refine ⟨⟨closure_minimal (Set.singleton_subset_iff.mpr hx.1) M.job.center_closed,
    isIrreducible_singleton.closure⟩, ?_⟩
  rintro S ⟨sub,hi⟩ leS y hy
  obtain ⟨z,hz⟩ := QuasiSober.sober hi.closure isClosed_closure
  have mz := closure_minimal sub M.job.center_closed hz.mem
  have zx : z ≤ x := hz.specializes (subset_closure (leS (subset_closure rfl)))
  have zy : z ≤ y := hz.specializes (subset_closure hy)
  exact specializes_iff_mem_closure.mp ((hx.2 mz zx).trans zy)

lemma test_motion (m : M.Climate) {L} (h : M.Test L)
    {p} (hp : ptMap L.src p ∈ M.job.param.sec.zeroSet) :
    ∃ u, ptMap M.gd.src u = ptMap L.src p ∧ ptMap M.gd.tgt u = ptMap L.dst p := by
  have sq := pb.isPullback L.src M.spIncl
  obtain ⟨a,ha,hb⟩ := h.projects
    (h.charted.pullback m.sp m.charted sq) _ _ sq.w.symm
  obtain ⟨z,rfl⟩ : p ∈ Set.range (ptMap (pb.fst L.src M.spIncl)) := by
    rw [sq.range_ptMap,m.range]
    exact hp
  have es : M.gdSp.arr ≫ M.gd.src = M.special.gd.src ≫ M.spIncl := by
    ext; exact M.gdSp.src ..
  have et : M.gdSp.arr ≫ M.gd.tgt = M.special.gd.tgt ≫ M.spIncl := by
    ext; exact M.gdSp.tgt ..
  refine ⟨ptMap (a ≫ M.gdSp.arr) z, ?_, ?_⟩
  · rw [← ptMap_comp, ← ptMap_comp, Category.assoc, es, ← Category.assoc, ha, sq.w]
  · rw [← ptMap_comp, ← ptMap_comp, Category.assoc, et, hb]

lemma climate_joint (m : M.Climate) {L} (h : M.Test L) : L.Joint := by
  refine ⟨h.toFine,h.tended,?_⟩
  intro p hp x hx
  have hy := h.tended hp
  obtain ⟨u,us,ut⟩ := test_motion m h hy.1
  rw [← us, ← ut]
  rw [← us] at hy
  constructor
  · intro le
    have h' := root_stable m hx (ptMap M.gd.inv u)
    have es : M.gd.inv ≫ M.gd.src = M.gd.tgt := by ext; exact M.gd.src_inv ..
    have et : M.gd.inv ≫ M.gd.tgt = M.gd.src := by ext; exact M.gd.tgt_inv ..
    rw [← ptMap_comp, ← ptMap_comp, es, et] at h'
    have := m.charted.t0
    exact (h' le).antisymm (hy.2 hx.1 (h' le))
  · intro e
    exact root_stable m hx u e.le

variable [RowsAPI R.k]

omit [ChartDimAPI R.k] in
lemma climate_rows (m : M.Climate) : Nonempty M.param.Rows :=
  M.param.rows m.charted m.normal m.dense

lemma pull_independent (m : M.Climate) {f g : M.space ⟶ N.space}
    (e : f = g) (a : M.gd.Map N.gd f) (b : M.gd.Map N.gd g)
    (h : M.param.Away N.param f) (k : M.param.Away N.param g) :
    VDivR.pull a h = VDivR.pull b k := by
  subst g
  obtain ⟨D⟩ := climate_rows m
  apply LinearMap.ext
  intro v
  apply D.ext (climate_good m)
  intro i
  unfold Parameter.Rows.val Parameter.Touch.eval
  rw [VDivR.eval_pull,VDivR.eval_pull]

lemma climate_transplant (m : M.Climate) (n : N.Climate)
    {f g : M.Map N} (e : f.map = g.map) :
    f.transplant = g.transplant := by
  have := ChartDimAPI.mono (ChartDimAPI.closed_immersion n.closed)
  have es : f.special.map = g.special.map := by
    rw [← cancel_mono N.spIncl,f.comm,g.comm,e]
  refine Farm.Transplant.ext (pull_independent m e f.gdMap g.gdMap f.away g.away) es ?_
  suffices ∀ {u v} (a : M.special.act.Equivariant N.special.act u)
      (b : M.special.act.Equivariant N.special.act v),
      u = v → HEq a.map b.map from
    this f.special.equivariant g.special.equivariant es
  rintro _ _ _ _ rfl
  rfl

lemma climate_bareR (m : M.Climate)
    (h : Function.Bijective (VDiv.bare (t := M.param))) :
    Function.Bijective (VDivR.bare (t := M.param)) := by
  constructor
  · obtain ⟨D⟩ := climate_rows m
    intro v w e
    apply D.ext (climate_good m)
    intro i
    have E := congrArg (VDivR.eval (t := M.param.bare)
      (D.row i).A (D.row i).x (D.row i).hx) e
    erw [VDivR.bare, VDivR.barePull, VDivR.eval_pull, VDivR.eval_pull] at E
    exact E
  · intro w
    induction w using RealCoeff.inductionOn with
    | add x y hx hy =>
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨y,rfl⟩ := hy
      exact ⟨x+y,map_add ..⟩
    | smul c x hx =>
      obtain ⟨x,rfl⟩ := hx
      exact ⟨c • x,map_smul ..⟩
    | of' x =>
      obtain ⟨x,rfl⟩ := h.2 x
      exact ⟨RealCoeff.of x,VDivR.bare_of _⟩

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
