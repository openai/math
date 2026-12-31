module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.EFee
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Tensor.Sheet.ForkOps

/-! # Closure of good raws under the basic operations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

namespace Raw

lemma supported_zero : (0 : T.Raw A).Supported :=
  Eventually.of_forall fun i _ => ⟨Sheet.support_single i.zero_mem,Sheet.support_single i.zero_mem⟩

variable {x : T.Raw A} {y : T.Raw B}

lemma Supported.shift (hx : x.Supported) (c : ℝ) : (x.shift c).Supported :=
  hx.mono fun i h t => by simpa only [Raw.shift,Sheet.support_shift] using h t

lemma Supported.act (hx : x.Supported) (e : A.Iso B) : (x.act e).Supported :=
  hx.mono fun i h t => by simpa only [Raw.act,Sheet.support_map] using h t

lemma Supported.mul (hx : x.Supported) (hy : y.Supported) : (x.mul y).Supported :=
  (hx.and hy).mono fun _ p t =>
    ⟨Sheet.support_zipWith (p.1 t).1 (p.2 t).1, Sheet.support_zipWith (p.1 t).2 (p.2 t).2⟩

lemma Supported.sum (hx : x.Supported) (hy : y.Supported) (h : A.Same B) :
    (x.sum h y).Supported :=
  (hx.and hy).mono fun i p t =>
    ⟨Sheet.support_fork ⟨_,i.zero_mem⟩ (by simpa using (p.1 t).1) (by simpa using (p.2 t).1),
     Sheet.support_fork ⟨_,i.zero_mem⟩ (by simpa using (p.1 t).2) (by simpa using (p.2 t).2)⟩

end Raw

namespace Scenario
variable {a : T.Scenario}

lemma Wi.replace_left {x x' : T.Raw A} (h : a.Wi x (.refl _) x')
    (y : T.Raw A) (J : ℝ) :
    a.V x (aid _) y J = a.V x' (aid _) y J := by
  simpa using h.left (aid _) y J

variable [SheetAPI]

lemma Wi.replace_right {x x' : T.Raw A} (h : a.Wi x (.refl _) x')
    (y : T.Raw A) (J : ℝ) :
    a.V y (aid _) x J = a.V y (aid _) x' J := by
  simpa using (h.right (aid _) y J).symm

lemma sane_zero (a : T.Scenario) (A : Row Wires) : a.Sane (0 : T.Raw A) := by
  have h {J : ℝ} (hJ : 0 < J) : a.V (0 : T.Raw A) (aid _) (0 : T.Raw A) J = ↑(J * Real.log A.dim) := by
    rw [←q_zero]
    refine tendsto_nhds_unique (a.tends_q ..) (tendsto_const_nhds.congr ?_)
    intro i
    exact (Ops.price_zero T A hJ i _).symm
  exact ⟨h,fun hJ => by rw [h hJ];exact EReal.coe_lt_top _,
    fun hJ => by rw [h hJ];exact EReal.coe_lt_top _⟩

variable {x x' : T.Raw A} {y y' : T.Raw B}

lemma Sane.shift (hx : a.Sane x) (c : ℝ) : a.Sane (x.shift c) where
  self hJ := by
    rw [V_shift_right,V_shift_left,add_assoc,←EReal.coe_add,add_neg_cancel,
      EReal.coe_zero,add_zero,hx.self hJ]
  left hJ := by rw [V_shift_left]; exact EReal.add_lt_top (hx.left hJ).ne (by simp)
  right hJ := by rw [V_shift_right]; exact EReal.add_lt_top (hx.right hJ).ne (by simp)

lemma V_mul {J : ℝ} (hx : a.V x (aid _) x' J < ⊤) (hy : a.V y (aid _) y' J < ⊤) :
    a.V (x.mul y) (aid _) (x'.mul y') J = a.V x (aid _) x' J + a.V y (aid _) y' J := by
  simpa only [tMap_aid] using! a.V_tensor _ _ _ _ _ _ _ hx hy

lemma mul_lt {J : ℝ} (hx : a.V x (aid _) x' J < ⊤) (hy : a.V y (aid _) y' J < ⊤) :
    a.V (x.mul y) (aid _) (x'.mul y') J < ⊤ := by
  rw [V_mul hx hy]
  exact EReal.add_lt_top hx.ne hy.ne

lemma Sane.mul (hx : a.Sane x) (hy : a.Sane y) : a.Sane (x.mul y) where
  self hJ := by
    rw [V_mul (hx.lt_top hx .rfl _ hJ) (hy.lt_top hy .rfl _ hJ),
      hx.self hJ,hy.self hJ,Row.dim_mul,Real.log_mul A.dim_ne_zero B.dim_ne_zero,
      mul_add,EReal.coe_add]
  left hJ := by
    rw [←(a.mul_origin A B).replace_right]
    exact mul_lt (hx.left hJ) (hy.left hJ)
  right hJ := by
    rw [←(a.mul_origin A B).replace_left]
    exact mul_lt (hx.right hJ) (hy.right hJ)

variable [ForkAPI]

section
variable (hc : a.Clear) {J : ℝ} (hJ : 0 < J)
    (sx : x.Supported) (sy : y.Supported) (sx' : x'.Supported) (sy' : y'.Supported)
include hc hJ sx sy sx' sy'

lemma sum_id (h : A.Same B) :
    a.Eprice (x.sum h y) (aid _) (x'.sum h y') J =
      a.Eprice x (aid _) x' J + a.Eprice y (aid _) y' J := by
  simpa only [bip.map_aid] using! a.sum hc hJ sx sy sx' sy' h h (aid _) (aid _)

lemma sum_lt (hx : a.V x (aid _) x' J < ⊤) (hy : a.V y (aid _) y' J < ⊤) (h : A.Same B) :
    a.V (x.sum h y) (aid _) (x'.sum h y') J < ⊤ := by
  rw [←a.Eprice_lt hJ, sum_id hc hJ sx sy sx' sy',ENNReal.add_lt_top,
    a.Eprice_lt hJ,a.Eprice_lt hJ]
  exact ⟨hx,hy⟩

end

lemma Sane.sum (hc : a.Clear) (sx : x.Supported) (sy : y.Supported)
    (hx : a.Sane x) (hy : a.Sane y) (h : A.Same B) :
    a.Sane (x.sum h y) where
  self hJ := by
    rw [←a.Eprice_self hJ,sum_id hc hJ sx sy sx sy,
      (a.Eprice_self hJ x).mpr (hx.self hJ),(a.Eprice_self hJ y).mpr (hy.self hJ),
      Row.dim_sum,ENNReal.ofReal_add A.dim_pos.le B.dim_pos.le]
  left hJ := by
    rw [←(a.wi_sum_origin hc h).replace_right]
    exact sum_lt hc hJ sx sy Raw.supported_zero Raw.supported_zero (hx.left hJ) (hy.left hJ) h
  right hJ := by
    rw [←(a.wi_sum_origin hc h).replace_left]
    exact sum_lt hc hJ Raw.supported_zero Raw.supported_zero sx sy (hx.right hJ) (hy.right hJ) h

end Scenario

namespace Ops

variable [SheetAPI] {x : T.Raw A} {y : T.Raw B}

theorem good_zero : (0 : T.Raw A).Good :=
  good_of_sane Raw.supported_zero (fun a => a.sane_zero A)

theorem good_shift (hx : x.Good) (c : ℝ) : (x.shift c).Good :=
  good_of_sane (hx.supported.shift c) (fun a => (hx.sane a).shift c)

theorem good_wi (hx : x.Good) (sy : y.Supported) (e : A.Iso B)
    (h : ∀ a : T.Scenario, a.Wi x e y) : y.Good :=
  good_of_sane sy (fun a => a.sane_wi (h a) (hx.sane a))

theorem good_act (hx : x.Good) (e : A.Iso B) : (x.act e).Good :=
  good_wi hx (hx.supported.act e) e (fun a => a.wi_act x e)

theorem good_mul (hx : x.Good) (hy : y.Good) : (x.mul y).Good :=
  good_of_sane (hx.supported.mul hy.supported) (fun a => (hx.sane a).mul (hy.sane a))

theorem good_sum [ForkAPI] (hc : ∀ a : T.Scenario, a.Clear)
    (hx : x.Good) (hy : y.Good) (h : A.Same B) : (x.sum h y).Good :=
  good_of_sane (hx.supported.sum hy.supported h)
    (fun a => (hx.sane a).sum (hc a) hx.supported hy.supported (hy.sane a) h)

end Ops
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
