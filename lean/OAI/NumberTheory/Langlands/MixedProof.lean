module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Mixed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.SilkRoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Panorama
public import OAI.NumberTheory.Langlands.AG.Excision
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.Fibers
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.LatticeModifications.Actor
import OAI.NumberTheory.Langlands.AG.GD.Action.ActionTuple

/-!
# The mixed law
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k] [ChowBM k]

lemma Branch.rel_zero [RatBoundAPI k] {X Y : Space k} {f : X ⟶ Y}
    (h : Branch f) (hf : BRep f) : RelBound DimLE f 0 := by
  refine RatBoundAPI.bound hf ?_
  intro U _ x v s
  have h' := (h.base s).comp (.of_isIso (ptIso k).hom)
  have g := h'.finiteMap.finiteType
  have := (h'.diagonal.formallyUnramified_diag g.representable).discrete
    g.locallyFiniteType (Field.toIsField k)
  rw [DimLE, dimBound_zero, dim_le_iff]
  intro y
  rw [dimCl_eq_zero.mpr (isMax_iff_closed.mpr isClosed_singleton)]
  exact le_rfl

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

variable (L : SlotLevel (S.profile i).word)
variable [JetOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]
  [BranchExcisionAPI R.k] [CycleAPI R.k] [Good (pt R.k)]
  [RatBoundAPI R.k] [ChowPointAPI R.k] [OpDetectAPI R.k]

lemma framed (hs : Speaks L) (hb : Branch (mark L)) :
    Framed (total L) (depth L) := by
  refine ⟨hb.bproper.rep.comp hs.room.rep, ?_, fun l => ?_⟩
  · have h := RelBound.precomp hs.room.rep hs.room.rel (hb.rel_zero hb.bproper.rep)
    simpa [total, depth, sub_eq_add_neg, add_comm] using h
  · refine ⟨max l L.s, le_max_left .., ⟨?_⟩⟩
    have e : (L.s : ℕ∞) ≤ ((max l L.s : ℕ) : ℕ∞) := by exact_mod_cast le_max_right ..
    exact (uBranch.pieceAction R.p R.k R.σ L.range (L.room.mono le_rfl e)).rightConst _

variable [Subsingleton R.I] [Grass.API] [FlatBasic R.k] [SmoothModelAPI R.k]
    [ChowModelAPI R.k] [GrassChowAPI R.k] [ProjB.CellAPI] [TotalChowAPI R.k]
    [Panorama R.p R.k R.n R.E]

lemma mixed (hs : Speaks L) (hb : Branch (mark L)) : Mixed L where
  rich := Panorama.rich
  lifts := Panorama.lift
  duality := Panorama.duality
  law D _ hi t h := by
    obtain ⟨_, _⟩ := Panorama.duality D
    have test : SmoothModel R.p D.S (D.d + D.j) :=
      (D.cell.bsmooth.smoothModel (D.smooth.smoothModel R.p D.pure)).perfection
    have sm := roomSilk L (pb.isPullback _ t) test
    obtain ⟨hg,hb'⟩ := (framed L hs hb).reading D hi h
    refine ⟨sm,sm.good,hg,?_⟩
    intro _ _ _ b d
    have H : (roomOrient L).Strong (-(depth L : ℤ)) := by
      simpa [depth,sub_eq_add_neg,add_comm] using hs.room
    constructor
    · simpa only [Op.base_eval,sub_neg_eq_add] using d.strong (H.base (pb.isPullback _ t))
    intro j hj
    let m : Bundle S i L.a → Op (total L) :=
      fun x => (roomOrient L).thenAs (interpret L x) rfl
    have hr := hb.bproper.rep
    have mj : Set.BijOn m {x | x.Order j} {o | o.HasDegree (-depth L+j)} := by
      have hm : Function.Bijective m := (H.bijective hr rfl).comp hs.bijective
      refine ⟨?_,hm.injective.injOn,?_⟩
      · exact fun x hx => H.degree.thenAs ((hs.order x j).mp hx) rfl
      · intro y hy
        obtain ⟨x,rfl⟩ := hm.surjective y
        refine ⟨x,(hs.order x j).mpr ?_,rfl⟩
        change (m x).HasDegree _ at hy
        simpa using H.reflect_degree hr hy
    rw [show D.m + ↑(depth L) - j = D.m - (-depth L+j) by ring]
    exact (hb' d (-depth L+j) (by omega)).comp mj

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
