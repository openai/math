module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Test

/-!
# Drop for comparable seating covariances
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

open scoped NNReal

namespace ModeAlg

variable (M : ModeAlg) {ι : Type} [Fintype ι]

lemma var_submatrix {κ : Type} [Fintype κ] (X : M.Sq ι) (f : κ → ι) (q : M.Rect κ Unit) :
    M.var (X.submatrix f f) q = M.var X (M.entry f * q) := by
  simp [var, M.submatrix_eq_mul, sandwich_apply, Matrix.mul_assoc]

lemma var_eye (X : M.Sq Unit) : M.var X (M.eye _) = X := by
  simp [var, sandwich_apply]

lemma rent_add (X Y : M.Sq Unit) : M.rent (X+Y) = M.rent X + M.rent Y := by
  rw [rent, map_add, mul_add]; rfl

end ModeAlg

namespace Arc
variable (D)

/-- Recenter the price of an individual. -/
lemma fare_leaf (x : Plug D.P A) (hx : D.L.spread x.stamp = false)
    {X : M.Sq A.pos} (h : X.IsHermitian) :
    D.L.fare (.leaf x) X =
    max (1 + M.a * D.L.charge x.stamp - M.rent (M.var X (D.L.query x))) 0 := by
  have e : D.L.tags (.leaf x) = (fun _ => false) := funext (fun _ => hx)
  rw [Meter.fare, D.L.bonuses_leaf, D.meter.individual hx, one_mul, e,
    D.jewel.rate_single (D.hermitian_sheet _ h), Meter.sheetOver,
    D.L.diag_leaf, D.L.queries_leaf, map_sub, map_smul]
  have tr : M.tr (M.eye Unit) = 1 := by simp [M.eye_eq]
  rw [tr, smul_eq_mul, mul_one, ModeAlg.rent, ModeAlg.var, ModeAlg.sandwich_apply,
    conjTranspose_conjTranspose]
  congr 1
  ring

end Arc

namespace Voice
variable {V : Voice D}

namespace Sale
variable {p : V.Air A} {k w : ℝ} {x : Plug D.P A}
variable (s : V.Sale p k w x)
include s

lemma fare (f : A.pos ↪ m.A.pos) {X : M.Sq m.A.pos} (h : X.IsHermitian) :
    D.L.fare (.leaf (x.plug f)) X =
    max (k - M.rent (M.var (X.submatrix f f) (V.col p))) 0 := by
  rw [D.fare_leaf (x.plug f) s.individual h, M.var_submatrix, D.L.query_plug, s.query, ← s.width]

variable [SurfaceTheorem]

lemma test_report (f : A.pos ↪ m.A.pos)
    {X} (hx : D.Legal m X) {i : m.Emb n} (hi : D.At i X)
    (J : Folio (Rule m E)) (ht : J.fees.Uses D.Formula) (hf : J.Fits w) :
    V.report i p (f.trans i.a) (k - M.rent (M.var (X.submatrix f f) (V.col p))) J.fees =
      D.mass (D.test (x.plug f) J) X := by
  rw [hi.weight hx (D.test_formula _ _ ht), Rule.weight, D.test_apply, ← hi.cov, report,
    ← J.fees_label]
  refine s.quote (f.trans i.a) (J.label _) hi.green (fun j hj => ?_) (hf.label _)
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hj
  rw [Folio.uses_fees] at ht
  exact (ht b hb).le n i

end Sale

namespace Audible
variable [SurfaceTheorem]

lemma report_drop (v : V.Audible) {p : V.Air A} (hp : V.live p = true)
    (f : A.pos ↪ m.A.pos)
    (J : CutTilt (Rule m E)) (ht : J.Uses D.Formula)
    {X Y} (hx : D.Legal m X) {i : m.Emb n} (hi : D.At i X)
    (hy : D.Legal m Y) {j : m.Emb d} (hj : D.At j Y)
    (h : M.PSD (Y-X)) {t s : ℝ}
    (hcost : t + M.rent (M.var (X.submatrix f f) (V.col p)) =
      s + M.rent (M.var (Y.submatrix f f) (V.col p))) :
    V.report i p (f.trans i.a) t J - V.report j p (f.trans j.a) s J ∈
    Set.Icc 0 (len N E * (max t 0 - max s 0) + (tariff J X - tariff J Y)) := by
  let k := t + M.rent (M.var (X.submatrix f f) (V.col p))
  obtain ⟨x, r⟩ := v.sale p k (max k (J.weightSum + 1)) hp (le_max_left ..)
    ((by linarith [J.weightSum_nonneg] : 0 < J.weightSum + 1).trans_le (le_max_right ..))
  obtain ⟨K, rfl, hf⟩ := Folio.lay J
  have hf' := hf.mono ((le_add_of_nonneg_right zero_le_one).trans (le_max_right k _))
  rw [show t = k - _ from (add_sub_cancel_right ..).symm,
    show s = k - _ from (sub_eq_iff_eq_add.mpr hcost).symm,
    r.test_report f hx hi K ht hf', r.test_report f hy hj K ht hf']
  refine ⟨sub_nonneg.mpr (D.surface.anti (D.test_formula _ _ ht) hx hy h), ?_⟩
  rw [← r.fare f hx.margin.hermitian, ← r.fare f hy.margin.hermitian]
  refine hx.test_drop hy h (x.plug f) r.individual _ ht ?_
  change K.Fits (len N x.cash)
  rw [r.payout]
  exact hf'

omit [SurfaceTheorem] in
private lemma re (p : V.Air A) (i : (m.plus A).Emb n) (t : ℝ) (J : CutTilt (Rule m E)) :
    V.report i p ((sndA m.A A).trans i.a) t (J.refMap fun T => T.extend (.plus m A)) =
      V.tune i p t J := by
  rw [report, ← CutTilt.refMap_comp]
  rfl

lemma tune_drop (v : V.Audible) {p : V.Air A} (hp : V.live p = true)
    (J : CutTilt (Rule m E)) (ht : J.Uses D.Formula)
    {X Y} (hx : D.Legal (m.plus A) X) {i : (m.plus A).Emb n} (hi : D.At i X)
    (hy : D.Legal (m.plus A) Y) {j : (m.plus A).Emb d} (hj : D.At j Y)
    (h : M.PSD (Y-X)) {t s : ℝ}
    (hcost : t + M.rent (M.var X.toBlocks₂₂ (V.col p)) =
      s + M.rent (M.var Y.toBlocks₂₂ (V.col p))) :
    V.tune i p t J - V.tune j p s J ∈
    Set.Icc 0 (len N E * (max t 0 - max s 0) + (tariff J X.toBlocks₁₁ - tariff J Y.toBlocks₁₁)) := by
  let K := J.refMap (fun T => T.extend (.plus m A))
  have hk : K.Uses D.Formula :=
    (CutTilt.uses_refMap ..).mpr
      (ht.mono fun _ hu => Rule.Template.extend hu _)
  have l (X : M.Sq (m.plus A).A.pos) :
      X.submatrix (Machine.Emb.plus m A).a (Machine.Emb.plus m A).a = X.toBlocks₁₁ := rfl
  have r' (X : M.Sq (m.plus A).A.pos) : X.submatrix (sndA m.A A) (sndA m.A A) = X.toBlocks₂₂ := rfl
  have r := v.report_drop hp (sndA m.A A) K hk hx hi hy hj h (t := t) (s := s)
    (by rw [r', r']; exact hcost)
  unfold K at r
  rw [re, re,
    tariff_extend _ (D.free_plus m A) J ht hx,
    tariff_extend _ (D.free_plus m A) J ht hy, l, l] at r
  exact r

end Audible
end Voice
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
