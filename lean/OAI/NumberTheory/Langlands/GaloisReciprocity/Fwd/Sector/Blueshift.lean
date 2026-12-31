module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Vertical
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Stock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LimitSpecAPI.SpecAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree

/-!
# Specialization along the rebasing route

Connect `HasPortal`, `HasDiscount` to upstream results of Paper 1.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections Arith
open scoped Ac

private def winLimit [GoodModelAPI] {I : Type} {u : UFrame I} {R : I → Arith} {S : Arith}
    {p : Passage u R S} {v w} (e : PlaceBridge p v w) {A B} (b : Bridge p A B) (a c : ℝ) :
    RankLimit u (fun i => Sb ((v i).reduce a c (A i).obj)) 1 (Sb (w.reduce a c B.obj)) where
  toFun := e.win b a c
  map_sup' := e.win_sup b
  map_inf' := e.win_inf b
  map_bot' := e.win_bot b
  map_top' := e.win_top b
  nonneg := .of_forall fun _ => zero_le_one
  tendsto_rk' V := (e.tendsto_deg_win b V).congr (fun _ => (one_mul _).symm)

public theorem hasPortal [Stock] [GoodModelAPI] [LimitSpecAPI] : HasPortal := by
  refine ⟨?_⟩
  intro I u _ D _ E _ e U
  refine ⟨fun i => Stock.places (D i) _, Stock.places E _, ?_⟩
  intro A B b l hl r
  have src (i) : ((D i).P.spec l).Good := (Stock.places _ _).spec hl
  have tgt : (E.P.spec l).Good := (Stock.places _ _).spec hl
  let br : PlaceBridge e.p (fun i => (D i).P.place l) (E.P.place l) := e.prime l
  refine ⟨winLimit br b 0 r, fun {_ _} h => ?_⟩
  exact LimitSpecAPI.tight br (fun i => (D i).P.spec l) (E.P.spec l) b h
    (h.visible_iff.mp (B.visible_of_dense _)) 0 r

private def tint {R : Arith} (c : {x : ℝ // 0 < x}) (X : R.C) (Y : (R.scale c).C)
    [IsTorsion X] [IsTorsion Y] (e : IsoA X Y) : RankHom (Sb X) (Sb Y) where
  toFun := e.hom.push
  map_sup' := e.hom.push_sup
  map_inf' := e.hom_isIso.monic.push_inf
  map_bot' := e.hom.push_bot
  map_top' := e.hom.push_top.trans e.hom_isIso.epic.range
  scale := c.val
  scale_nonneg := c.property.le
  rk_apply' V := congrArg (c.val * ·) (R.deg_push_of_monic e.hom_isIso.monic V)

public theorem hasDiscount [Stock] (uniq : ∀ {R : Arith} [IsDense R] {v : R.Place}
    (s t : Specialization v), s.Good → t.Good → s = t) : HasDiscount := by
  constructor
  intro D _ x _ U
  refine ⟨?_,fun A => (A.scale_neutral _).mpr,?_⟩
  · intro A p hp r
    let c := discount x
    let Q := (D.scale c).P
    have h : (D.P.place p).Scales (c := c) (Q.place p) c := (D.P.place p).scales_scale c
    have : (D.P.spec p).Good := (Stock.places _ _).spec hp
    have : (Q.spec p).Good := (Stock.places _ _).spec hp
    have eq : Q.spec p = (D.P.spec p).scale h := uniq _ _ ‹_› (by infer_instance)
    have hb : c.val * (r * Real.exp x) = r := by
      change Real.exp (-x) * _ = _
      rw [Real.exp_neg]; field_simp
    let Y : (D.R.scale c).C := Q.reduce p 0 r ((A.scale c).obj)
    refine ⟨tint c (D.P.reduce p 0 (r * Real.exp x) A.obj) Y
      (h.reduceIso (mul_zero _) hb A.obj), c.property, fun V => ?_⟩
    exact (congrArg (fun s : Specialization (Q.place p) => s.sp 0 r (A.scale c) V) eq).trans
      ((D.P.spec p).scale_sp h (mul_zero _) hb A V)
  · intro A V r hr
    erw [Paid,EReal.neg_le,Bundle.scale_d, mul_comm r, ← EReal.coe_neg, ← mul_neg, EReal.coe_mul, EReal.coe_neg]
    exact (scaleE (discount x)).monotone (EReal.neg_le.mp hr)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
