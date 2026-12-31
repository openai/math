module

public import OAI.NumberTheory.Langlands.BTSubspaces
public import OAI.NumberTheory.Langlands.LMS.Hom
public import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Bounded subsystem as a (not necessarily complete) LMS

Those points order-bounded by shifts of zero.
Inheritance boilerplate adapted from our module `LMS.Subsystem`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {b : Bool} (S : LMS C b) {A B : Row C}
    {x : S A} {y : S B}

theorem boundCore_act (e : A.Iso B) (hx : IsScalarBound 0 x) :
    IsScalarBound 0 (S.act e x) := by
  obtain ⟨s, l, u⟩ := hx
  refine ⟨s, ?_⟩
  simpa only [S.act_shift, S.act_zero] using And.intro (S.act_mono e l) (S.act_mono e u)

theorem boundCore_sum (h : A.Same B) (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    IsScalarBound 0 (S.sum h x y) := by
  obtain ⟨s, l, u⟩ := hx
  obtain ⟨t, l', u'⟩ := hy
  refine ⟨max s t, ?_⟩
  rw [← S.sum_zero_zero h, ← S.sum_shift, ← S.sum_shift]
  constructor
  · exact S.sum_mono h
      ((shift_mono_right _ (neg_le_neg (le_max_left ..))).trans l)
      ((shift_mono_right _ (neg_le_neg (le_max_right ..))).trans l')
  · exact S.sum_mono h
      (u.trans (shift_mono_right _ (le_max_left ..)))
      (u'.trans (shift_mono_right _ (le_max_right ..)))


theorem boundCore_mul (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    IsScalarBound 0 (S.mul x y) := by
  obtain ⟨s, l, u⟩ := hx
  obtain ⟨t, l', u'⟩ := hy
  have hlo := S.mul_mono l l'
  have hup := S.mul_mono u u'
  rw [S.shift_mul_shift, S.mul_zero_zero] at hlo hup
  exact .of_le hlo hup

def boundCore : LMS C false where
  Pt A := ScalarBound (0 : S A)
  zero := ⟨⟨0, .refl _⟩⟩
  complete := by simp
  cat := by simp
  mass := S.mass
  rk_zero := S.rk_zero
  act e x := ⟨S.act e x.val, S.boundCore_act e x.property⟩
  sum h x y := ⟨S.sum h x.val y.val, S.boundCore_sum h x.property y.property⟩
  mul x y := ⟨S.mul x.val y.val, S.boundCore_mul x.property y.property⟩
  act_refl x := Subtype.ext (S.act_refl x.val)
  act_trans e f x := Subtype.ext (S.act_trans e f x.val)
  act_zero e := Subtype.ext (S.act_zero e)
  act_sum e f h x y := Subtype.ext (S.act_sum e f h x.val y.val)
  act_sumAssoc h k x y z := Subtype.ext (S.act_sumAssoc h k x.val y.val z.val)
  act_sumComm h x y := Subtype.ext (S.act_sumComm h x.val y.val)
  sum_zero_zero h := Subtype.ext (S.sum_zero_zero h)
  act_mul e f x y := Subtype.ext (S.act_mul e f x.val y.val)
  act_mulAssoc x y z := Subtype.ext (S.act_mulAssoc x.val y.val z.val)
  act_mulComm x y := Subtype.ext (S.act_mulComm x.val y.val)
  act_oneMul x := Subtype.ext (S.act_oneMul x.val)
  act_mulOne x := Subtype.ext (S.act_mulOne x.val)
  act_sumMul h x y z := Subtype.ext (S.act_sumMul h x.val y.val z.val)
  act_mulSum h x y z := Subtype.ext (S.act_mulSum h x.val y.val z.val)
  mul_zero_zero a b := Subtype.ext (S.mul_zero_zero a b)
  rk_act e x := S.rk_act e x.val
  act_shift e x t := Subtype.ext (S.act_shift e x.val t)
  rk_sum h x y := S.rk_sum h x.val y.val
  sum_shift h x y t := Subtype.ext (S.sum_shift h x.val y.val t)
  sum_sup h x x' y y' := Subtype.ext (S.sum_sup h x.val x'.val y.val y'.val)
  rk_mul x y := S.rk_mul x.val y.val
  shift_mul x y t := Subtype.ext (S.shift_mul x.val y.val t)
  mul_sup_left x x' y := Subtype.ext (S.mul_sup_left x.val x'.val y.val)
  gap_shear x y := S.gap_shear x.val y.val
  act_mono e := fun x y h => S.act_mono e (a := x.val) (b := y.val) h
  sum_interval h x x' y z ha hb := by
    obtain ⟨w, hw⟩ := S.sum_interval h (x := x.val) (x' := x'.val) (y := y.val)
      (z := z.val) ha hb
    have hlo : S.sum h x.val y.val ≤ S.sum h w y.val := hw ▸ ha
    have hup : S.sum h w y.val ≤ S.sum h x'.val y.val := hw ▸ hb
    exact ⟨⟨w, .of_mem x.property x'.property
      (((S.sum_le_sum h).mp hlo).1) (((S.sum_le_sum h).mp hup).1)⟩, Subtype.ext hw⟩

def boundCoreHom : S.boundCore.Hom S where
  toFun x := x.val
  map_zero _ := rfl
  map_act _ _ := rfl
  map_shift _ _ := rfl
  map_sum _ _ _ := rfl
  map_mul _ _ := rfl
  map_sup _ _ := rfl
  map_inf _ _ := rfl

theorem boundCore_bound (x y : S.boundCore A) : IsScalarBound x y :=
  ScalarBound.isScalarBound x y

end OAI.NumberTheory.Langlands.LMS
