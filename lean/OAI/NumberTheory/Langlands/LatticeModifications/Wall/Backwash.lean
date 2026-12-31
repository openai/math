module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reflux
public import OAI.NumberTheory.Langlands.AG.TopAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooke.Bay
public import OAI.NumberTheory.Langlands.AG.CycleAPI
import OAI.NumberTheory.Langlands.AG.Air
import OAI.NumberTheory.Langlands.AG.EulerPositive
import OAI.NumberTheory.Langlands.AG.Excess
import OAI.NumberTheory.Langlands.AG.IsoAbove.BirTop

/-! # Specialization measure on the spooled model -/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands
open Langlands.AG Space

variable {R : Roster} {S : Shape R} {l : ℕ} {T : Trait S}

private noncomputable def floe (S : Shape R) (l : ℕ) :
    S.atlas l ⟶ (Layer.plain S l).space :=
  prod.lift (toPt _ ≫ R.origin) (𝟙 _)

private lemma floe_pb (S : Shape R) (l : ℕ) :
    IsPullback (toPt _) (floe S l) R.origin prod.fst :=
  .of_bot (by exact .id_vert _) rfl (prod.isPullback ..)

variable (M : Model (Layer.plain S l) T)

private lemma square :
    IsPullback M.spIncl M.special.base M.map (floe S l) := by
  have t : IsPullback M.spIncl M.special.map M.map (Layer.plain S l).spIncl :=
    pb.isPullback ..
  let X := Layer.plain S l
  have h : IsIso X.spBase := by
    refine ⟨⟨⟨fun x => ⟨(R.origin.app (),x),rfl⟩,?_⟩,?_,rfl⟩⟩
    · intro _ _ f x
      exact Subtype.ext (Prod.ext (map_zero (core.map _ f).hom).symm rfl)
    · ext _ x
      exact Subtype.ext (Prod.ext x.2.symm rfl)
  have b : IsPullback X.spIncl X.spBase (𝟙 _) (floe S l) :=
    .of_vert_isIso ⟨by ext _ x; exact Prod.ext x.2 rfl⟩
  exact t.paste_vert b

public lemma Model.special_over_plain :
    ∃ b, IsPullback M.spIncl M.special.base M.map b :=
  ⟨_,square M⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]

variable (R) in
/-- Line normalization. -/
public structure Swell : Prop where
  strong : R.lineOp.Strong (-1)
  closed : ClosedImm R.origin
  eval [Good R.line] :
    (eulerAt R.coordinate R.origin).eval (R.lineOp.eval (ptClass _)) = ptClass _

variable [NeZero l]
variable [CycleAPI R.k] [ChowPointAPI R.k] [ChartChow R.k] [ECyAPI R.k]
    [ChartDimAPI R.k]
    [CarrierAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k]
    [Brooke.Bay R]

public lemma Model.reflux (v : M.Valid) (w : Swell R)
    (h : (S.atlasOp l).Strong (-S.rawDim l)) : M.Reflux := by
  let L := Layer.plain S l
  let d := S.rawDim l
  have bl : PerfectQP R.line := Brooke.Bay.line
  have ba : PerfectQP (S.atlas l) := Brooke.Bay.raw ..
  have bt : PerfectQP (R.line ×ₛ S.atlas l) := Brooke.Bay.strand ..
  have bt : PerfectQP L.space := bt
  have bm : PerfectQP M.space := v.proper.rep (.id_horiz _) bt
  have := bl.good
  have := ba.good
  have : Good (R.line ×ₛ S.atlas l) := bt.good
  have : Good L.space := bt.good
  have : Good M.space := bm.good
  have ht : (S.strand l).Strong (-(S.rawDim l + 1)) := by
    rw [neg_add_rev]
    exact w.strong.thenAs (h.base _) _
  have dt : DimLE L.space (d+1) := ht.wind.dimLE

  have og : IsOpen L.generic :=
    Brooke.Bay.generic.preimage (continuous_ptMap _)
  obtain ⟨dm,hit⟩ := v.iso.dim_hits og bm.charted bt.charted dt v.dense

  let b := floe_pb S l
  let p := square M
  let q := p.flip.paste_horiz b
  have htHit (x : L.space.Pt) (hx : HasDim x (d+1)) : x ∈ L.generic := by
    intro hc
    obtain ⟨y,rfl⟩ := b.flip.range_ptMap.ge hc
    have := (CycleAPI.ptMap_le (floe S l) y).trans (h.wind.dimLE.iDim_le y)
    rw [hx.iDim_eq] at this
    exact (not_lt_of_ge this) (by exact lt_add_one d)

  have bb := v.proper.base p
  have bs := bb.rep (.id_horiz _) ba
  have cs := ChartedAPI.closed_base w.closed q
  have ds : DimLE M.special.space d := by
    apply dim_le_iff.mpr
    intro x
    let y := ptMap M.spIncl x
    rw [← bs.charted.dimCl_immersion bm.charted (ChartDimAPI.closed_immersion cs)]
    have ng : ptMap M.map y ∉ L.generic := by
      intro hg
      exact hg ⟨_, (q.pt_comm x).trans (ptMap_comp ..)⟩
    have ne : iDim y ≠ d+1 := fun e => ng (hit _ ((dm.hasDim_iff ..).2 e))
    exact le_trans (dm.hasDim_iff y _ |>.mpr rfl).le
      (dimBound_mono (by have := dm.iDim_le y; omega))
  have rs := q.flip.range_ptMap
  rw [Ground.range_origin, ← QC.Sec.zeroSet_pull] at rs

  have bij := v.iso.ecy_bijective og v.proper bm.charted bt.charted dt v.dense htHit
  have tgrade : Model.strandBase ∈ grade L.space (d+1) := by
    have := ht.degree.eval (pt_duality _).degree
    rwa [zero_sub, neg_neg] at this
  obtain ⟨tc,te⟩ := ECy.exists_eval_id bt tgrade
  have ex : ∃! y, M.TotalCurrent y := by
    obtain ⟨mc,me⟩ := bij.2 tc
    refine ⟨_,⟨ECy.eval_grade (𝟙 _) mc,?_⟩,?_⟩
    · rw [← ECy.eval_push v.proper bt.chart (.id_horiz _),me,te]
    · rintro y ⟨hg,hy⟩
      obtain ⟨mg,rfl⟩ := ECy.exists_eval_id bm hg
      rw [← ECy.eval_push v.proper bt.chart (.id_horiz _)] at hy
      have eq := bij.1 ((ECy.eval_id_injective bt (hy.trans te.symm)).trans me.symm)
      rw [eq]

  refine ⟨ba,bm,dm,bs,ds,bb,cs,rs,ex,?_,?_⟩
  · rw [Model.foam, dite_eq_left (inferInstance : Good M.space)]
    exact (by
      simpa using (eulerAt_degree (QC.unit_isLine _) M.param.sec cs.carries
        rs.ge).eval (Classical.epsilon_spec ex.exists).1)
  · rw [Model.foam, dite_eq_left (inferInstance : Good M.space)]
    let E := eulerAt R.coordinate R.origin
    have e : (E.base b).base p.flip = eulerAt M.param.sec M.spIncl := by
      erw [Op.base_base]
      exact eulerAt_base (QC.unit_isLine _) R.coordinate w.closed.carries
        R.range_origin.ge q
    erw [← e, ← Op.eval_push_base _ (v.proper.bproper_of_target bt) p.flip,
      (Classical.epsilon_spec ex.exists).2]
    let s := (prod.isPullback R.line (S.atlas l)).flip
    have inc :=
      E.exchange ((S.atlasOp l).base s) b (R.lineOp.eval (ptClass _))
    erw [← Op.base_eval, w.eval, ← Op.base_eval, Op.base_base] at inc
    change _ = ((S.atlasOp l).base (.id_horiz _)).eval (ptClass _) at inc
    rw [Op.base_id] at inc
    unfold Model.strandBase Shape.strand Ground.river
    erw [Op.thenAs_eval _ _ _ (h.rep.base s)]
    exact inc

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
