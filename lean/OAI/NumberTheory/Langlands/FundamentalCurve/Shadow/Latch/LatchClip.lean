module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchMeters
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch.LatchRaise
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.LScalar
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic

/-!
# Two clips on a parcel

Given a quotient D of a wire (after level realization), clip another
wire onto it. This yields

* image, itself a quotient of the new wire, with lower bound on every
  displacement layer, and pointwise bounded above by the old parcel at
  compact places.
* cokernel, a quotient of the initial wire, with exact point rank.

Here all is after a unit-size amplification.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch
open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

variable {L : T.Level}
open Transverse

private theorem hm [EvalPointKit B.R] [SlopeKit B.R]
    (x : L.CompactPt) (X : B.R.N) :
    x.eval.point ((i L).c (j L X)) = r B X :=
  (x.eval.point_apply _).trans ((flat x (L.wire X) 0).trans (L.wire_rank _))

theorem clip [L.CompactLaws] [EvalPointKit B.R] [SlopeKit B.R]
    (h : Strong (fun U : B.R.N.op => r B U.unop))
    {m n D} (d : Box L m D) (hn : 0 ≤ n) :
    (∃ E, Box L n E ∧
      (∀ (x : L.CompactPt) t, 0 ≤ t → min (x.slope D t) n ≤ x.slope E t) ∧
      (∀ x : L.CompactPt, x.point E ≤ x.point D)) ∧
    (∃ F, Box L m F ∧ ∀ p : Point L.H, p F = p D - min (p D) n) := by
  obtain ⟨X,hx,q,hq⟩ := d
  obtain ⟨Y,hy⟩ : ∃ Y, r B Y = n := let ⟨Y,hy⟩ := h.all_sizes n hn; ⟨Y.unop,hy⟩
  obtain ⟨W,g,k⟩ := enters h X Y
  let s := stem g (j L) q
  have size (Z) : len B.R.N (Z ⊗ₒ W) = len B.R.N Z := by
    rw [len_tObj,show len B.R.N W = 1 from k.1,mul_one]
  have cost (p : Point L.H) : p (D ⊗ₒ j L W) = p D := by
    rw [p.tensor,dotwire,k.1,mul_one]
  constructor
  · refine ⟨s.range.obj,⟨Y ⊗ₒ W,(size _).trans hy,_,s.factor_epic⟩,?_,?_⟩
    · intro x t ht
      rw [← hy]
      apply slope_range k x.eval (j L) (i L).cT (i L).exactC.rightExact
        (hm x) _ hq ht
      exact ((i L).bundle (L.wire W)).isBundle
    · intro x
      exact (small x s.range.incl_monic).trans_eq (cost _)
  · refine ⟨s.range.quot,⟨X ⊗ₒ W,(size _).trans hx,?_⟩,?_⟩
    · exact ⟨_, (((j L).mul X W).inv_epic.seq
        ((L.H.rightExact_right _).map_epic hq)).seq s.range.proj_epic⟩
    · intro p
      rw [← hy, ← stem_rank k p (j L) (dotwire p) hq,
          p.rep.rk_map,p.rep_point,Point.arrow,cost]
      exact (sub_sub_cancel _ _).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Latch

