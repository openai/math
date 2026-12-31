module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LensDimAPI.LensDim
public import OAI.NumberTheory.Langlands.AG.ConstructibleAPI
import OAI.NumberTheory.Langlands.AG.ChartedDimension

/-! Dimension for finite-fibered proper maps. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Langlands

open Langlands.AG _root_.CategoryTheory Space Set

variable {k : Type} [Field k] [IsAlgClosed k] [ChartDimAPI k] [FiberDimAPI]
  {X Y : Space k} {f : X ⟶ Y} {d : ℤ}

private lemma lift_qp (hx : PerfectQP X) (hy : PerfectQP Y)
    (hd : DimLE Y d) (hn : RatFin f) : DimLE X d := by
  have := hx.charted.noetherian
  have := hy.charted.noetherian
  have := hx.charted.t0
  have h := (FiberDimAPI.law hx.locallyFiniteExpansion hy.locallyFiniteExpansion f .univ).upper 0 (by
    intro y _ hc
    obtain ⟨y', hy'⟩ := hy.charted.exists_ratPt hc.isLocallyClosed (singleton_nonempty y)
    obtain rfl := mem_singleton_iff.mp hy'
    rw [univ_inter, hn.fiber hx.charted hy.charted]
    apply dimSet_le_iff.mpr
    rintro _ ⟨x, rfl⟩
    rw [dimCl_eq_zero.mpr (isMax_iff_closed.mpr (hx.charted.isClosed_ratPt x.val))]
    exact le_rfl)
  rw [dimSet_univ, add_zero] at h
  exact (h.trans dimSet_le_dim).trans hd

public theorem lensDimProof : LensDimAPI k where
  lift {_ _ f _} hx hy hd hf hn := by
    obtain ⟨Y, g, hg, hs⟩ := hy.atlas
    have hz := (hf.rep.pb_snd g).domain hg.domain
    have hl := lift_qp hz hg.domain
      (hg.domain.charted.dimLE_etale hy hg.etale hd)
      (hn.base (pb.isPullback ..))
    refine hz.charted.dimLE_dense hx (f := pb.fst f g) ?_ hl
    change Dense _
    rw [(pb.isPullback ..).range_ptMap, range_eq_univ.mpr hs, preimage_univ]
    exact dense_univ

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
