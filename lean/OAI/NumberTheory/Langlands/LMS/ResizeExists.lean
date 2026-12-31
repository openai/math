module

public import OAI.NumberTheory.Langlands.LMS.ResizeAPI
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Geometry.Langlands.Rescaled.BTRescaled
import OAI.Geometry.Langlands.Rescaled.CAT0Rescaled

/-!
# Existence of recentering and rescaling
-/

namespace OAI.NumberTheory.Langlands.LMS

open Geometry.Langlands

noncomputable section

variable {X : Type*}

/-- Same BT space, with rank recentered. -/
def Based (_o : X) := X

variable {o : X}

def Based.val (x : Based o) : X := x

instance : Zero (Based o) := ⟨o⟩

instance [MetricSpace X] : MetricSpace (Based o) := (inferInstance : MetricSpace X)
instance [MetricSpace X] [CompleteSpace X] : CompleteSpace (Based o) :=
  (inferInstance : CompleteSpace X)
instance [MetricSpace X] [CAT0 X] : CAT0 (Based o) := (inferInstance : CAT0 X)
instance [Lattice X] : Lattice (Based o) := (inferInstance : Lattice X)

variable [Lattice X] [Ranked X]

instance : Ranked (Based o) where
  rk x := rk x.val - rk o
  rk_strictMono x y h := sub_lt_sub_right (rk_strictMono (a := x.val) (b := y.val) h) _
  rk_sup_add_rk_inf x y := by
    change rk (x.val ⊔ y.val) - _ + (rk (x.val ⊓ y.val) - _) = _
    linarith [rk_sup_add_rk_inf x.val y.val]

theorem Based.gap_val (x y : Based o) : gap x y = gap x.val y.val :=
  sub_sub_sub_cancel_right (rk x.val) (rk (x.val ⊓ y.val)) (rk o)

variable [BT X]

set_option backward.isDefEq.respectTransparency.types false in
instance : BT (Based o) where
  mass := BT.mass X
  mass_nonneg := BT.mass_nonneg
  shift x t := (shift x.val t : X)
  shift_zero x := shift_zero x.val
  shift_shift x := shift_shift x.val
  shift_mono {x y} := shift_mono (x := x.val) (y := y.val)
  rk_shift x t := by
    change rk (shift x.val t) - rk o = rk x.val - rk o + _
    rw [rk_shift]; ring
  integrable_gap x y := by
    simp only [Based.gap_val]
    exact BT.integrable_gap x.val y.val

instance [MetricSpace X] [BTMetric X] : BTMetric (Based o) where
  dist_eq_d₂ x y := by
    simp only [d₂, Based.gap_val]
    exact dist_eq_d₂ x.val y.val

variable {C : Ac} [Tensor C] [Rows C] {t : Bool} {S : LMS C t} (c : PosReal) (p : S.Section)

theorem section_unit : p 1 = 0 := by
  rw [← S.mul_inj_left (p 1), ← S.act_inj (.oneMul _)]
  rw [← p.mul, p.act, S.act_oneMul]

theorem point_inj {α : Type*} {o : α} {c : PosReal} {x y : Rescaled c (Based o)}
    (h : x.val.val = y.val.val) : x = y := Rescaled.val_injective h

def resized : LMS C t where
  Pt A := Rescaled c (Based (p A))
  complete ht A := by have := S.complete ht A; infer_instance
  cat ht A := by have := S.cat ht A; infer_instance
  mass := S.mass
  rk_zero A := by change c.val * (rk (p A) - rk (p A)) = 0; simp
  act e x := ⟨S.act e x.val.val⟩
  sum h x y := ⟨S.sum h x.val.val y.val.val⟩
  mul {A B} x y := ⟨(S.mul x.val.val y.val.val : S (A * B))⟩
  act_refl x := point_inj (S.act_refl x.val.val)
  act_trans e f x := point_inj (S.act_trans e f x.val.val)
  act_sum e f h x y := point_inj (S.act_sum e f h x.val.val y.val.val)
  act_sumAssoc h k x y z := point_inj (S.act_sumAssoc h k x.val.val y.val.val z.val.val)
  act_sumComm h x y := point_inj (S.act_sumComm h x.val.val y.val.val)
  act_mul e f x y := point_inj (S.act_mul e f x.val.val y.val.val)
  act_mulAssoc x y z := point_inj (S.act_mulAssoc x.val.val y.val.val z.val.val)
  act_mulComm x y := point_inj (S.act_mulComm x.val.val y.val.val)
  act_sumMul h x y z := point_inj (S.act_sumMul h x.val.val y.val.val z.val.val)
  act_mulSum h x y z := point_inj (S.act_mulSum h x.val.val y.val.val z.val.val)
  act_shift e x r := point_inj (S.act_shift e x.val.val (r/c))
  sum_shift h x y r := point_inj (S.sum_shift h x.val.val y.val.val (r/c))
  sum_sup h x x' y y' := point_inj (S.sum_sup h x.val.val x'.val.val y.val.val y'.val.val)
  shift_mul x y r := point_inj (S.shift_mul x.val.val y.val.val (r/c))
  mul_sup_left x x' y := point_inj (S.mul_sup_left x.val.val x'.val.val y.val.val)
  act_zero e := point_inj (p.act e)
  sum_zero_zero h := point_inj (p.sum h).symm
  mul_zero_zero A B := point_inj (p.mul A B).symm
  act_oneMul x := by
    apply point_inj
    change S.act _ (S.mul (p 1) x.val.val) = x.val.val
    rw [section_unit, S.act_oneMul]
  act_mulOne x := by
    apply point_inj
    change S.act _ (S.mul x.val.val (p 1)) = x.val.val
    rw [section_unit, S.act_mulOne]
  act_mono e x y h := S.act_mono e (a := x.val.val) (b := y.val.val) h
  rk_act {A B} e x := by
    change c.val * (rk (S.act e x.val.val) - rk (p B)) =
      c.val * (rk x.val.val - rk (p A))
    rw [← p.act e, S.rk_act, S.rk_act]
  rk_sum {A B} h x y := by
    change _ * (c.val * (rk (S.sum h x.val.val y.val.val) - rk (p _))) =
      _ * (c.val * (rk x.val.val - rk (p A))) + _ * (c.val * (rk y.val.val - rk (p B)))
    rw [p.sum h, mul_left_comm, mul_sub h.sum.dim, S.rk_sum, S.rk_sum]
    ring
  rk_mul {A B} x y := by
    change c.val * (rk (S.mul x.val.val y.val.val) - rk (p _)) =
      c.val * (rk x.val.val - rk (p A)) + c.val * (rk y.val.val - rk (p B))
    rw [p.mul, S.rk_mul, S.rk_mul]
    ring
  sum_interval h x x' y z hx hy := by
    obtain ⟨w, hw⟩ := S.sum_interval h (x := x.val.val) (x' := x'.val.val)
      (y := y.val.val) (z := z.val.val) hx hy
    exact ⟨⟨w⟩, point_inj hw⟩
  gap_shear x y := by
    rw [Rescaled.gap_eq_mul, Rescaled.gap_eq_mul, Based.gap_val, Based.gap_val, mul_left_comm]
    exact congrArg (c.val * ·) (S.gap_shear x.val.val y.val.val)

def resize : Resize p c (resized c p) where
  toFun x := ⟨x⟩
  pos := c.property
  bijective _ := ⟨by intro x y h; cases h; rfl, fun x => ⟨x.val.val, rfl⟩⟩
  dist_eq _ _ := rfl
  le_iff _ _ := Iff.rfl
  rk_eq _ := rfl
  map_center _ := rfl
  map_shift x s := by
    apply point_inj
    change shift x s = shift x (c * s / c)
    rw [mul_div_cancel_left₀ _ c.property.ne']
  map_act _ _ := rfl
  map_sum _ _ _ := rfl
  map_mul _ _ := rfl

end
universe u

public theorem resizeTheory : ResizeTheory.{u} where
  exists_resize p c hc := ⟨_, ⟨resize ⟨c, hc⟩ p⟩⟩

end OAI.NumberTheory.Langlands.LMS
