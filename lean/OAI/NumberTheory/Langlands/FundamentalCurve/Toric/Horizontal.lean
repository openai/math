module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Check
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Global
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Budget.BudgetDegree
public import OAI.NumberTheory.Langlands.SectorAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.HB.Law.HBLaw

/-!
# Horizontal law for ordinary axes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections


open OC ArithmeticIntersections.Toric

@[simp] lemma roof_weight (B : Base) [B.Regular] : (roof B).weight = 1 :=
  B.weight_rat_place _

variable {s : Scale} {B : Base} (r : Realization s B)

lemma neutral_shelf (a : ℝ) : (shelf r a).Neutral :=
  (r.good ⊥).neutral _

lemma rational_kernel (X Y : Wire s) {F : LField} {M : Mat X.space Y.space F}
    (h : M.Admissible) : (r.obj X).Rational (r.map X Y M).ker := by
  obtain ⟨m,hm⟩ := h
  exact ((r.good F).budget hm).rational_ker

lemma integral_head (a t : ℝ) :
    (axes r a).E.Integral (axes r a).E ((axes r a).head t) :=
  paid_head.integral r (bin s a) (bin s a)

lemma integral_rot (a : ℝ) (ζ : DyadRoot) :
    (axes r a).E.Integral (axes r a).E ((axes r a).rot ζ) :=
  (paid_unit (root_over.mpr le_rfl)).integral r (bin s a) (bin s a)

variable [RawAPI]

lemma rational_pkt (a : ℝ) (P : Site) (t : ℝ) :
    (axes r a).E.Rational ((axes r a).pkt P t) :=
  rational_kernel r (bin s a) (bin s (a - max t 0)) (fair_lin _).adm

lemma rational_brackets (a b : ℝ) (q) {t} (ht : 0 ≤ t) :
    ((axes r a).E.tensor (axes r b).E).Rational (brackets r a b q t) :=
  rational_kernel r (pair s a b) (pair s (a - t) (b - q * t)) (paid_br _ ht).adm


variable [B.Valid]

lemma pkt_height (P : Site) {a t : ℝ} (ht : 0 ≤ t) (hw : t ≤ a) :
    - (axes r a).E.d ((axes r a).pkt P t) ≤ (((a - t) * P.height + a) * t : ℝ) := by
  obtain ⟨F,h⟩ := (site_event P).exists
  rw [pkt_jet r h, jet, max_eq_left ht]
  have g := ((paid_xy h ht).arch r (bin s a) (bin s (a - t))).neg_d_ker
    (neutral_shelf r a) (neutral_shelf r (a - t))
  refine g.trans (EReal.coe_le_coe_iff.mpr ?_)
  rw [Arith.Place.deg_twist, roof_weight, one_mul]
  have := P.height_nonneg
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (show _ * (a - t) ≤ _ by nlinarith)
  exact ((len B.R.G).sb_mono le_top).trans_eq <| ((len B.R.G).sb_top _).trans
    ((rank_shelf r _).trans (max_eq_left (sub_nonneg.mpr hw)))

theorem axes_law {a} (ha : 0 ≤ a) : (axes r a).Law where
  neutral := neutral_shelf r a
  rank := (rank_shelf r a).trans (max_eq_left ha)
  mono := mono_pkt r
  packet_rank P t := (rank_pkt r P).trans (by rw [max_eq_left ha])
  rational := rational_pkt r a
  fill := fill_pkt r
  height P _ ht := pkt_height r P ht.1 ht.2
  integral_head := integral_head r a
  idempotent _ := head_idem r
  range _ := (head_both r).1
  ker _ := (head_both r).2
  integral_rot := integral_rot r a
  rot_one := rot_one r
  rot_mul := rot_mul r
  rot_pkt ζ P _ := rot_pkt r ζ P

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
