module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Ridge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.DepthAdd
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Blending deep tables
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

open Tiles
variable (p : Pixel X)

theorem facet_deep_le (x : p.pane → S.Flag i) (k : p.pane) :
    L.facet s (L.base.deep p x) ≤ L.facet s (L.base.layer (p.shape k) (x k)) := by
  rw [← L.law.proj_deep p x k, ← L.facet_into _ (p.partition.mask k).starts]
  exact (L.facet_le _).mpr ((L.law.into_le ..).mpr le_rfl)

theorem blend_deep_le (x : p.pane → S.Flag i) (y : p.pane → S.Flag j) :
    L.blend X.side (L.facet X.side (L.base.deep p x)) (L.facet X.side (L.base.deep p y)) ≤
      L.facet X.side (L.base.deep p
        (fun k => S.run (.left i j) (x k) + S.run (.right i j) (y k))) := by
  obtain ⟨v, hv⟩ := L.ridge X
    (L.blend X.side (L.facet X.side (L.base.deep p x)) (L.facet X.side (L.base.deep p y)))
  rw [hv, (p.split L.law).le_iff]
  intro k
  apply (L.law.into_le (p.partition.mask k).starts ..).mp
  rw [← hv, L.facet_into, L.law.proj_deep]
  refine (L.blend_mono (L.facet_deep_le X.side p x k)
    (L.facet_deep_le X.side p y k)).trans ?_
  rw [← p.partition.side k]
  exact L.blend_layer ..

theorem rk_deep (x : p.pane → S.Flag i) (hx : ∀ k, (x k).InRange 0 1) :
    rk (L.base.deep p x) = ∑ k, p.wt k * (x k).mean := by
  rw [(p.split L.law).rk_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [L.law.proj_deep, L.law.rk_layer _ _ (hx k), ← mul_assoc, p.wt_mul_rank L.law]

theorem blend_deep {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1)
    (x : p.pane → S.Flag i) (y : p.pane → S.Flag j)
    (hx : ∀ k, (x k).InRange 0 u) (hy : ∀ k, (y k).InRange 0 v) :
    L.blend X.side (L.facet X.side (L.base.deep p x)) (L.facet X.side (L.base.deep p y)) =
      L.facet X.side (L.base.deep p
        (fun k => S.run (.left i j) (x k) + S.run (.right i j) (y k))) := by
  apply eq_of_le_of_rk_ge (L.blend_deep_le p x y)
  rw [← sub_le_sub_iff_left ((L.r X.side).M.bundle (b.spark (i.prod j))).deg]
  rw [← Arith.Bundle.Panel.colen, ← Arith.Bundle.Panel.colen, colen_blend,
    colen_rk, colen_rk, colen_rk,
    L.rk_deep p x (fun k => (hx k).mono le_rfl (by linarith)),
    L.rk_deep p y (fun k => (hy k).mono le_rfl (by linarith)),
    L.rk_deep]
  · rw [← mul_add, ← Finset.sum_add_distrib]
    apply le_of_eq
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Score2.toScore_add, Score.mean_add, Rack.mean_run, Rack.mean_run, mul_add]
    · exact (S.run_inRange _ (hx k)).l2.l1
    · exact (S.run_inRange _ (hy k)).l2.l1
  · intro k
    exact ((S.run_inRange _ (hx k)).add (S.run_inRange _ (hy k))).mono (by simp) huv

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
