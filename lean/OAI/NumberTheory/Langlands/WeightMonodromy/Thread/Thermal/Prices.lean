module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Scenario.Wit
import OAI.NumberTheory.Langlands.AcBasic

/-! # Scenario log-price comparisons -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

namespace Scenario

variable (a : T.Scenario)
variable (x : T.Raw A) (y : T.Raw B)

section
variable [SheetAPI]

set_option backward.isDefEq.respectTransparency.types false in
lemma V_zero (J : ℝ) : a.V x 0 y J = ⊥ := by
  apply tendsto_nhds_unique (a.tends _ _ _ _)
  apply tendsto_const_nhds.congr'
  filter_upwards [over_zero K A.obj B.obj] with i h
  rw [v,h,cost_rung_zero (a.law i), trim,EReal.bot_div_of_pos_ne_top
    (by simpa using i.s_pos) (by simp),EReal.bot_sub]

set_option backward.isDefEq.respectTransparency.types false in
lemma V_shift_left (f : Mor A.obj B.obj) (c J : ℝ) :
    a.V (x.shift c) f y J = a.V x f y J + c := by
  apply tendsto_nhds_unique (a.tends _ _ _ _)
  apply (tendsto_add_real (a.tends _ _ _ _) tendsto_const_nhds).congr
  intro i
  have e : a.dn (x.shift c) i = (a.dn x i).shift (i.s*c) := rfl
  rw [v,v,e,rung_shift_left,(a.law i).sheet.shift,trim_shift]

set_option backward.isDefEq.respectTransparency.types false in
lemma V_shift_right (f : Mor A.obj B.obj) (c J : ℝ) :
    a.V x f (y.shift c) J = a.V x f y J + ↑(-c) := by
  apply tendsto_nhds_unique (a.tends _ _ _ _)
  apply (tendsto_add_real (a.tends _ _ _ _) tendsto_const_nhds).congr
  intro i
  have e : a.up (y.shift c) i = (a.up y i).shift (-(i.s*c)) := rfl
  rw [v,v,e,rung_shift_right,(a.law i).sheet.shift,← mul_neg,trim_shift]

set_option backward.isDefEq.respectTransparency.types false in
lemma V_tensor (x' : T.Raw D) (y' : T.Raw E) (f : Mor A.obj B.obj) (g : Mor D.obj E.obj) (J : ℝ)
    (hx : a.V x f y J < ⊤) (hy : a.V x' g y' J < ⊤) :
    a.V (x.mul x') (f ⊗ₐ g) (y.mul y') J = a.V x f y J + a.V x' g y' J := by
  apply tendsto_nhds_unique (a.tends _ _ _ _)
  apply (tends_sum (a.tends ..) (a.tends ..) hx hy).congr'
  have hg : ∀ᶠ i in omega.f, bg (A*D) i = bg A i + bg D i :=
    tendsto_n.eventually (LogGrade.repr_mul A.grade D.grade)
  filter_upwards [hg, over_tensor K f g] with i h e
  have dx : a.dn (x.mul x') i = outer (a.dn x i) (a.dn x' i) := rfl
  have uy : a.up (y.mul y') i = outer (a.up y i) (a.up y' i) := rfl
  erw [v,v,v, h, mul_add, e, dx,uy,rung_tensor,(a.law i).sheet.mul, trim_add]

set_option backward.isDefEq.respectTransparency.types false in
lemma V_sew (h : A.Same D) (f : Mor A.obj D.obj) (g : Mor D.obj B.obj)
    (J L : ℝ) (hx : a.V x f (0 : T.Raw D) J < ⊤) (hy : a.V (0 : T.Raw D) g y L < ⊤) :
    a.V x (f ≫ₐ g) y (J+L) ≤ a.V x f (0 : T.Raw D) J + a.V (0 : T.Raw D) g y L := by
  apply le_of_tendsto_of_tendsto (a.tends ..) (tends_sum (a.tends ..) (a.tends ..) hx hy)
  filter_upwards [over_seq K f g] with i e
  erw [v,v,v,e,bg_eq h,←trim_add,←add_mul,mul_add]
  apply trim_mono
  exact cost_rung_sew (a.law i) (a.side i) ..

end

variable [SheetAPI]

namespace Sane

variable {a x y}

lemma left_lt (hx : a.Sane x) (_h : A.Same B) (f : Mor A.obj B.obj)
    {J : ℝ} (hJ : 0 < J) :
    a.V x f (0 : T.Raw B) J < ⊤ := by
  have le := (a.origin (A := A) (B := B) f).right (aid _) x J
  rw [Mor.aid_seq] at le
  exact le.trans_lt (hx.left hJ)

lemma right_lt (hy : a.Sane y) (h : A.Same B) (f : Mor A.obj B.obj)
    {J : ℝ} (hJ : 0 < J) :
    a.V (0 : T.Raw A) f y J < ⊤ := by
  have le := (a.origin f).left h (aid _) y J
  rw [Mor.seq_aid] at le
  exact le.trans_lt (hy.right hJ)

lemma lt_top (hx : a.Sane x) (hy : a.Sane y) (h : A.Same B) (f : Mor A.obj B.obj)
    {J : ℝ} (hJ : 0 < J) :
    a.V x f y J < ⊤ := by
  have l := hx.left_lt h f (half_pos hJ)
  have r := hy.right (half_pos hJ)
  have le := a.V_sew x y h _ _ _ _ l r
  rw [Mor.seq_aid,add_halves] at le
  exact le.trans_lt (EReal.add_lt_top l.ne r.ne)

end Sane

omit [SheetAPI] in
lemma tends_mul {α : Type} {l : Filter α} {f : α → ℝ} {g : α → EReal}
    {c : ℝ} {d : EReal} (hf : Tendsto f l (𝓝 c)) (hg : Tendsto g l (𝓝 d)) (hc : 0 < c) :
    Tendsto (fun i => f i * g i) l (𝓝 (c * d)) := by
  have e : (c : EReal) ≠ 0 := by simpa using hc.ne'
  exact EReal.Tendsto.mul (EReal.tendsto_coe.mpr hf) hg (.inl e) (.inl e)
    (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))

omit [SheetAPI] in
lemma mul_lt_top {c : ℝ} {d : EReal} (hc : 0 < c) (hd : d < ⊤) :
    (c : EReal) * d < ⊤ := by
  induction d
  · rw [EReal.mul_bot_of_pos (by simpa)]
    exact bot_lt_top
  · rw [←EReal.coe_mul]
    exact EReal.coe_lt_top _
  · exact (lt_irrefl _ hd).elim

set_option backward.isDefEq.respectTransparency.types false in
lemma V_convex (f : Mor A.obj B.obj) (J L : ℝ)
    (hx : a.V x f y J < ⊤) (hy : a.V x f y L < ⊤)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hs : c + d = 1) :
    a.V x f y (c*J+d*L) ≤ c * a.V x f y J + d * a.V x f y L := by
  apply le_of_tendsto_of_tendsto (a.tends ..)
    (tends_sum (tends_mul tendsto_const_nhds (a.tends ..) hc)
      (tends_mul tendsto_const_nhds (a.tends ..) hd) (mul_lt_top hc hx) (mul_lt_top hd hy))
  filter_upwards with i
  erw [v,v,v,← trim_mul _ _ _ hc.le, ←trim_mul _ _ _ hd.le, ←trim_add,
    add_mul,mul_assoc,mul_assoc d,mul_add,mul_left_comm i.s c,mul_left_comm i.s d]
  apply trim_mono
  exact cost_convex (a.law i) (a.side i) _ _ _ _ hc.le hd.le hs

end Scenario

namespace Ops

variable (T : Thermal K) [SheetAPI]

lemma price_zero (A : Row Wires) {J : ℝ} (hJ : 0 < J) (i : Index) (w : T.Sample i) :
    T.price (0 : T.Raw A) 0 J i w = 0 := by
  change trim _ _ _ = _
  rw [Raw.dn_zero,Raw.up_zero,cost_origin (T.law i w) (T.side i w),trim_real,
    abs_of_pos (mul_pos i.s_pos hJ),mul_assoc,mul_div_cancel_left₀ _ i.s_pos.ne',
    sub_self,EReal.coe_zero]

lemma price_mul (x x' : T.Raw A) (y y' : T.Raw B) (J : ℝ) (i : Index) (w : T.Sample i) :
    T.price (x.mul y) (x'.mul y') J i w = T.price x x' J i w + T.price y y' J i w := by
  have c : logCard ((A*B).Raw i.n) = _ := logCard_prod (A.Raw i.n) (B.Raw i.n)
  have d : (x.mul y).dn i (T.tag i w) = outer (x.dn i _) (y.dn i _) := rfl
  have u : (x'.mul y').up i (T.tag i w) = outer (x'.up i _) (y'.up i _) := rfl
  erw [price,c,mul_add,d,u,connect_outer, (T.law i w).sheet.mul]
  exact trim_add ..

set_option backward.isDefEq.respectTransparency.types false in
omit [SheetAPI] in
lemma price_act (e : A.Iso B) (x y : T.Raw A) :
    ∀ᶠ i in omega.f, ∀ J w, T.price (x.act e) (y.act e) J i w = T.price x y J i w := by
  filter_upwards [over_inverse K e.toIsoA,bg_card A,bg_card B] with i h c d J w
  have l : (x.act e).dn i (T.tag i w) = send (e.hom.wireOver K i.n) (x.dn i _) := rfl
  have r : (y.act e).up i (T.tag i w) = send (e.inv.wireOver K i.n)ᵀ (y.up i _) := rfl
  rw [price,l,r,←connect_send,←send_mul,h,send_one,price,c,d,bg_eq e.same,e.dim_eq]

end Ops
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
