module
import OAI.NumberTheory.Langlands.AG.Spread
public import OAI.NumberTheory.Langlands.AG.RatFin

import OAI.NumberTheory.Langlands.AG.UniversallyClosed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightAtlas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ChangeLaw.Change
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Cross
public import OAI.NumberTheory.Langlands.AG.ChartedClosedPts

/-! Propagation by crossing at low level. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory Set

variable {R : Roster} {S : Shape R}


namespace Shape

open Langlands

variable [WeightAtlasAPI R] [ChartDimAPI R.k] [S.BedAPI]
  {l : ℕ} [NeZero l]

lemma canopy_exists [S.OrbitLaw] {s} (e : (S.gd l).Eye (S.overhead l) s) :
    ∃ b : Badge S (baseAlg R.k), s = b.canopy l := by
  have g := S.bed l
  have hx := g.charted.red e.closed.isLocallyClosed
  have hc := g.charted.red_closed e.closed
  obtain ⟨x,h⟩ := g.charted.exists_ratPt e.closed.isLocallyClosed e.irred.nonempty
  obtain ⟨x₀,rfl⟩ := hx.exists_ratPt_lift g.charted (f := ((S.atlas l).red s).ι)
    (by rw [range_red]; exact h)
  obtain ⟨i,hi⟩ := WeightAtlasAPI.inspect (((S.atlas l).red s).ι.app x₀)
  obtain ⟨b,hb⟩ := OrbitLaw.through hx e.dim hc (by rw [range_red]; exact e.stable) x₀ _ hi
  refine ⟨b, Eq.symm ?_⟩
  rw [Badge.canopy,beneath,Badge.low,hb,hi]
  exact g.minimal e ((S.gd l).isClosed_hull _) ((S.gd l).stable_hull _)
    (GD.hull_min (singleton_subset_iff.mpr h) e.closed e.stable)
    ⟨_,(S.gd l).subset_hull rfl⟩

variable [S.CrossingLaw] {b : Badge S (baseAlg R.k)} {m : ℕ} [NeZero m]

lemma canopy_preimage (hb : (S.gd l).Eye (S.overhead l) (b.canopy l))
    (h : (l : ℕ∞) ≤ m) : ptMap (S.forget h) ⁻¹' b.canopy l = b.canopy m := by
  have hc := hb.closed.preimage (continuous_ptMap (S.forget h))
  have root (u : ℕ) : ratPt (b.low u) ∈ b.canopy u := by
    rw [Badge.canopy,beneath]
    exact (S.gd u).subset_hull rfl
  refine Set.Subset.antisymm ?_ (GD.hull_min (singleton_subset_iff.mpr ?_) hc
    (hb.stable.preimage (S.forgetMap h)))
  · have g := S.bed l
    have c : IsClosed (b.canopy m) := (S.gd m).isClosed_hull _
    have st : (S.gd m).Stable (b.canopy m) := (S.gd m).stable_hull _
    by_contra e
    obtain ⟨x,hx,hn⟩ := (S.bed m).charted.exists_ratPt
      (hc.isLocallyClosed.inter c.isOpen_compl.isLocallyClosed)
      (Set.sdiff_nonempty.mpr e)
    obtain ⟨i,hi⟩ := WeightAtlasAPI.inspect x
    let Y := (S.atlas l).red (b.canopy l)
    have yt := g.charted.red hb.closed.isLocallyClosed
    have yc := g.charted.red_closed hb.closed
    have ya := Cup.cart_red g.charted g.fresh.toAiry hb.closed hb.stable
    have yr := spread_irred yc.pt.isInducing (by rw [range_red]; exact hb.irred)
    obtain ⟨u,hu⟩ := yt.exists_ratPt_lift g.charted (f := Y.ι) (y := b.low l)
      (by rw [range_red]; exact root _)
    obtain ⟨v,hv⟩ := yt.exists_ratPt_lift g.charted (f := Y.ι) (y := (S.forget h).app x)
      (by rw [range_red]; exact hx)
    obtain ⟨a,ha,_,_,_,_,hh⟩ := S.crossing_cart ya yt hb.dim yr u v b.data i.x hu.symm
      (by rw [hv,← hi,forget_forget])
    let p : (S.gd m).arr (baseAlg R.k) := ⟨b.low m,_,ha.lower le_top⟩
    apply hn
    rw [← hi, ← hh,ha.forget_act]
    exact (st (ratPt p)).mp (root _)
  · rw [beneath,mem_preimage,ptMap_ratPt,Badge.low,forget_forget]
    exact root _

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable (S)

lemma canopyAPI [S.OrbitLaw] [S.ChangeLaw] : S.CanopyAPI where
  represents e := canopy_exists e
  propagate {l m} _ _ {b} hb h := by
    have p := canopy_preimage hb h
    have x := (S.bed l).charted
    have y := S.bed m
    refine ⟨⟨?_,?_,?_,?_⟩,p⟩
    · exact (S.gd m).isClosed_hull _
    · exact (S.gd m).stable_hull _
    · let Y := (S.atlas l).red (b.canopy l)
      have sq := pb.isPullback (S.forget h) Y.ι
      have cx := x.red hb.closed.isLocallyClosed
      have cy := y.charted.pullback cx x sq
      have d := (ChangeLaw.shift (S := S) h).dim sq cx hb.dim rfl
      have v := Cup.Slim.range cy y.charted d (pb.fst (S.forget h) Y.ι)
      rw [sq.range_ptMap,range_red,p] at v
      exact v.dim_red y.charted ((S.gd m).isClosed_hull _)
    · exact y.fresh.hull_irred y.charted isIrreducible_singleton

end Shape
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
