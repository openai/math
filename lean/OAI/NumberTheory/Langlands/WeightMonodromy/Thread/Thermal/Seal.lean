module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.RawOps
public import OAI.NumberTheory.Langlands.Charts.SeamDefs

/-! # Pricing law for scenario seams -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

class ClearAPI : Prop where
  clear {K : Type} [Field K] {T : Thermal K} (a : T.Scenario) : a.Clear

variable [SheetAPI] [ForkAPI] [ClearAPI]

def charts (T : Thermal K) : Charts Wires where
  carrier A := {x : T.Raw A // x.Good}
  origin _ := ⟨0,Ops.good_zero⟩
  shift x t := ⟨_,Ops.good_shift x.2 t⟩
  act e x := ⟨_,Ops.good_act x.2 e⟩
  sum h x y := ⟨_,Ops.good_sum ClearAPI.clear x.2 y.2 h⟩
  mul x y := ⟨_,Ops.good_mul x.2 y.2⟩

namespace Scenario
variable (a : T.Scenario)

def bill : T.charts.Price where
  p x f y J := rf J (a.V x.1 f y.1 J)

def rel : T.charts.Rel where
  holds x f y := a.Wit x.1 f y.1

lemma stable : a.rel.Stable where
  sum_left h k z w := Wit.sum_left w z.2.supported h k
  sum_right {_ _ _ x y _} h k z w :=
    Wit.sum_right w x.2.supported y.2.supported z.2.supported h k
  mul_left _ z w := Wit.mul_left w z.2.supported
  mul_right _ z w := Wit.mul_right w z.2.supported
  shift _ t w := Wit.shift w t

lemma finite (h : A.Same B) (x : T.charts A) (f : Mor A.obj B.obj) (y : T.charts B)
    {J : ℝ} (hJ : 0 < J) : a.V x.1 f y.1 J < ⊤ :=
  (x.2.sane a).lt_top (y.2.sane a) h f hJ

lemma efin (h : A.Same B) (x : T.charts A) (f : Mor A.obj B.obj) (y : T.charts B)
    {J : ℝ} (hJ : 0 < J) : a.Eprice x.1 f y.1 J ≠ ⊤ :=
  ((a.Eprice_lt hJ).mpr (a.finite h x f y hJ)).ne

lemma ok_left : a.bill.LeftOK a.rel where
  toStable := a.stable
  mono {_ _ _} h k {_ y _} w g z _ hJ :=
    rf_mono hJ (a.finite k y g z hJ) (Wit.left w h g z.1 _)

lemma ok_right : a.bill.RightOK a.rel where
  toStable := a.stable
  mono {_ _ _} _ k {x _ _} w g z _ hJ :=
    rf_mono hJ (a.finite k z g x hJ) (Wit.right w g z.1 _)

section
variable {R : T.charts.Rel} (j : ∀ {A B} {x : T.charts A} {y : T.charts B} {f},
  a.Wit x.1 f y.1 → R x f y)
include j

lemma ji {x : T.charts A} {y : T.charts B} {e : A.Iso B}
    (w : a.Wi x.1 e y.1) : R.Iso x e y := ⟨j w.1,j w.2⟩

lemma structural : R.Structural where
  origin _ f := by apply j; exact a.origin f
  act e x := by apply a.ji j; exact a.wi_act x.1 e
  inl h x y := by apply j; exact a.inl x.2.supported y.2.supported h
  inr h x y := by apply j; exact a.inr x.2.supported y.2.supported h
  fst h x y := by apply j; exact a.fst x.2.supported y.2.supported h
  snd h x y := by apply j; exact a.snd x.2.supported y.2.supported h
  diag x := by apply j; exact a.diag (ClearAPI.clear a) x.2.supported
  codiag x := by apply j; exact a.codiag (ClearAPI.clear a) x.2.supported
  mul_one x := by apply a.ji j; exact a.mul_one x.1
  one_mul x := by apply a.ji j; exact a.one_mul x.1
  mul_comm x y := by apply a.ji j; exact a.comm x.1 y.1
  mul_assoc x y z := by apply a.ji j; exact a.assoc x.1 y.1 z.1
  mul_origin A B := by apply a.ji j; exact a.mul_origin A B
  mul_shift x y s t := by apply a.ji j; exact a.mul_shift x.1 y.1 s t
  shift_zero x := by apply a.ji j; exact a.shift_zero x.1
  shift_shift x s t := by apply a.ji j; exact a.shift_shift x.1 s t
  shift_mono x _ _ h := by apply j; exact a.shift_mono x.2.supported h

end

section
omit [SheetAPI] [ForkAPI] [ClearAPI]

lemma shift_rule {v w : EReal} {J t : ℝ} (hJ : 0 < J) (h : v = w + t) :
    rf J v = Real.exp (t/J) * rf J w := by
  rw [h,rf_add hJ,rf_real,mul_comm]

lemma sew_rule {v w z : EReal} {J K : ℝ} (hJ : 0 < J) (hK : 0 < K)
    (hv : v < ⊤) (hw : w < ⊤) (h : z ≤ v+w) :
    rf (J+K) z ^ (J+K) ≤ rf J v ^ J * rf K w ^ K := by
  rw [rf_rpow (add_pos hJ hK), rf_rpow hJ, rf_rpow hK, ←rf_add zero_lt_one]
  exact rf_mono zero_lt_one (EReal.add_lt_top hv.ne hw.ne) h

lemma convex_rule {v w z : EReal} {J K c d : ℝ} (hJ : 0 < J) (hK : 0 < K)
    (hc : 0 < c) (hd : 0 < d) (hv : v < ⊤) (hw : w < ⊤) (h : z ≤ c*v + d*w) :
    rf (c*J+d*K) z ^ (c*J+d*K) ≤ rf J v ^ (c*J) * rf K w ^ (d*K) := by
  rw [rf_rpow (add_pos (mul_pos hc hJ) (mul_pos hd hK)),
    rf_rpow_mul hJ, rf_rpow_mul hK, ←rf_add zero_lt_one]
  exact rf_mono zero_lt_one (EReal.add_lt_top (mul_lt_top hc hv).ne (mul_lt_top hd hw).ne) h

end

lemma bill_good : a.bill.Good where
  lower := a.structural (fun w => ⟨a.rel,a.ok_left,w⟩)
  upper := a.structural (fun w => ⟨a.rel,a.ok_right,w⟩)
  nonneg _ _ _ _ _ _ := rf_nonneg ..
  zero _ x y _ hJ := (congrArg (rf _) (a.V_zero x.1 y.1 _)).trans (rf_bot hJ)
  shift_left _ x f y t _ hJ := shift_rule hJ (a.V_shift_left x.1 y.1 f t _)
  shift_right _ x f y t _ hJ := shift_rule hJ (a.V_shift_right x.1 y.1 f t _)
  partner x _ hJ := (congrArg (rf _) ((x.2.sane a).self hJ)).trans (rf_dim hJ _)
  sum h k l x x' f g y y' _ hJ := by
    have l' := h.symm.trans (l.trans k)
    have e := a.sum (ClearAPI.clear a) hJ x.2.supported x'.2.supported y.2.supported y'.2.supported h k f g
    exact (congrArg ENNReal.toReal e).trans (ENNReal.toReal_add (a.efin l x f y hJ) (a.efin l' x' g y' hJ))
  face h k l x x' u y y' tri _ hJ := by
    have l' := h.symm.trans (l.trans k)
    have e := a.face (ClearAPI.clear a) hJ x.2.supported x'.2.supported y.2.supported y'.2.supported h k u tri
    have r := ENNReal.toReal_mono (a.efin (h.left.symm.trans (l.trans k.left))
      (T.charts.sum h x x') u (T.charts.sum k y y') hJ) e
    rw [ENNReal.toReal_add (a.efin l x _ y hJ) (a.efin l' x' _ y' hJ)] at r
    exact r
  mul h k x x' f g y y' _ hJ := by
    have e := a.V_tensor x.1 y.1 x'.1 y'.1 f g _ (a.finite h x f y hJ) (a.finite k x' g y' hJ)
    exact (congrArg (rf _) e).trans (rf_add hJ _ _)
  sew h k x f g y _ _ hJ hK := by
    have v := a.finite h x f (T.charts.origin _) hJ
    have w := a.finite k (T.charts.origin _) g y hK
    exact sew_rule hJ hK v w (a.V_sew x.1 y.1 h f g _ _ v w)
  convex h x f y _ _ hJ hK _ _ hc hd hs := by
    have v := a.finite h x f y hJ
    have w := a.finite h x f y hK
    exact convex_rule hJ hK hc hd v w (a.V_convex x.1 y.1 f _ _ v w hc hd hs)

lemma bill_Q (x y : T.charts A) {J : ℝ} (hJ : 0 < J) :
    a.bill.Q x y J = rf J (a.q x.1 y.1 J) :=
  a.Q_id hJ x.1 y.1

end Scenario
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
