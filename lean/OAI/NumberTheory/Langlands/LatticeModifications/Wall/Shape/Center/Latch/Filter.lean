module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Bisect
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FluorWatch
import OAI.NumberTheory.Langlands.AG.EStamp.Partition

/-!
# Polarized profile outside the discarded support
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {q : Eon} {r : ℕ}
variable [ReelBase R]
variable {c : S.Center} {T : Trait S} {n : ℕ+} {L : c.Latch T n}
  (h : q.Valid S 0) (k : L.level ≤ q.l)

namespace Cut

variable {h k} (B : L.Cut h k)

abbrev discarded := (L.sunnySeam h k).supp \ B.sunny.supp

lemma closed : IsClosed B.discarded := B.sunny_part.closed_complement

lemma stable : (L.Snode h k).gd.Stable B.discarded :=
  (L.sunnySeam h k).stable_region.diff B.sunny.stable_region

lemma avoids : (L.Snode h k).cap ⊆ B.discardedᶜ := by
  intro x hx g
  apply g.2
  rw [B.sunny_support]
  exact ⟨g.1,hx⟩

lemma sunny_subset : B.sunny.supp ⊆ (L.Snode h k).cap := by
  rw [B.sunny_support]; exact Set.inter_subset_right

lemma sees {X} (t : EO.Profile (L.Snode h k).gd X)
    (a : t.Cut B.discardedᶜ Set.univ)
    {b} (d : t.Sees B.sunny b) :
    t.Sees (L.sunnySeam h k) b := by
  refine EStamp.Same.trans d ((B.sunny_part.pull _).same_full ?_)
  rw [EStamp.pull_supp, EStamp.pull_supp]
  exact (Set.preimage_mono B.sunny_part.subset).antisymm fun x hx =>
    by_contra fun g => ((a.iff x).mp trivial) ⟨hx,g⟩

end Cut

namespace Radiant

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
variable (F : L.Radiant)

abbrev scopeMap := (L.cloak.S.porchMap h c k).trans F.sunnyMap

lemma seam_same : (L.sunnySeam h k).Same (F.P.d.pull (F.scopeMap h k)) := by
  let i := (L.cloak.sHom.twist_equivariant (h.reed c.i Unit) k).map.trans
    (L.M.lug.porchMap h c k)
  let j := (L.cloak.S.porchMap h c k).trans L.cloak.s_equivariant.map
  have e : i.arr = j.arr := hom_ext fun _ _ =>
    Reframe.Arrow.ext rfl ((Actor.lower_lower ..).trans (Actor.lower_lower ..).symm)
  exact EStamp.Same.trans
    (L.cloak.stamp.related_pull (F := i) (F' := j) (.ofEq rfl e))
    (F.stamp.symm.pull (L.cloak.S.porchMap h c k))

variable {h k} {X : Space R.k} (t : EO.Profile (L.Snode h k).gd X)

lemma penetrate [ZariskiSep (S.uTrim 1)] [TrayAPI R.p R.k R.n R.E]
    (W : h.Ride c (t.post (L.Sview h k).map))
    {b} (hb : t.Sees (L.sunnySeam h k) b) :
    ∃ f : X ⟶ F.P.W, f ≫ F.P.g = W.P.traffic ∧
      b.Same (F.P.d.pull (GD.fromDiscrete _ f)) := by
  have r : ((t.post (F.scopeMap h k)).post F.P.action.map).Rect W.P.traffic := by
    refine EO.Profile.Rect.post_same (P := t)
      (F := (L.Sview h k).map.trans (h.streetMap c))
      (J := (F.scopeMap h k).trans F.P.action.map) ?_ ?_ W.upright
    · rw [L.cloak.S.street h c k F.fits, ← F.over, Category.assoc]
    · exact (L.cloak.S.street_arr h c k F.fits).trans
        (congrArg ((L.cloak.S.porchMap h c k).arr ≫ ·) F.arr.symm)
  have := F.P.zariski
  obtain ⟨f,r,e⟩ := r.lift F.P.action.cart
  exact ⟨f,e, EO.Profile.Sees.rect (P := t.post (F.scopeMap h k)) (s := F.P.d)
    (EStamp.Same.trans hb ((F.seam_same h k).pull t.map)) r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch.Radiant
