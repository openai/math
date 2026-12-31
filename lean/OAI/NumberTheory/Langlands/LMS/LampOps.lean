module

public import OAI.NumberTheory.Langlands.RankHom
public import OAI.NumberTheory.Langlands.BTLamp
public import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Lamps in a local metric system

Action by row isomorphisms, sum, cylinder.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {t : Bool}
  (G : LMS C t) {A B : Row C}

theorem isLamp_act (e : A.Iso B) {x : G A} (hx : IsLamp x) : IsLamp (G.act e x) where
  nonneg := G.act_zero e ▸ G.act_mono e hx.nonneg
  le_one := by rw [← G.act_zero e, ← G.act_shift]; exact G.act_mono e hx.le_one
  tight := by rw [← G.act_zero e, ← G.act_shift, G.gap_act, G.rk_act, G.rk_act, hx.tight]

def lampAct (e : A.Iso B) : Lamp (G A) ≃o Lamp (G B) where
  toFun x := ⟨_, G.isLamp_act e x.isLamp⟩
  invFun y := ⟨_, G.isLamp_act e.symm y.isLamp⟩
  left_inv _ := Lamp.ext (G.act_symm_act ..)
  right_inv _ := Lamp.ext (G.act_act_symm ..)
  map_rel_iff' := G.act_le_act e

@[simp] theorem val_lampAct (e : A.Iso B) (x : Lamp (G A)) :
    (G.lampAct e x).val = G.act e x.val := rfl

@[simp] theorem lampAct_symm (e : A.Iso B) : (G.lampAct e).symm = G.lampAct e.symm := rfl

theorem isLamp_sum (h : A.Same B) {x : G A} {y : G B} (hx : IsLamp x) (hy : IsLamp y) :
    IsLamp (G.sum h x y) where
  nonneg := G.sum_zero_zero h ▸ G.sum_mono h hx.nonneg hy.nonneg
  le_one := by rw [← G.sum_zero_zero h, ← G.sum_shift]; exact G.sum_mono h hx.le_one hy.le_one
  tight := by
    apply mul_left_cancel₀ h.sum.dim_pos.ne'
    rw [G.rk_zero, sub_zero, ← G.sum_zero_zero h, ← G.sum_shift, G.gap_sum, hx.tight, hy.tight,
      G.rk_zero, G.rk_zero, mul_div_assoc' h.sum.dim, G.rk_sum]
    ring

def lampSum (h : A.Same B) (x : Lamp (G A)) (y : Lamp (G B)) : Lamp (G h.sum) :=
  ⟨_, G.isLamp_sum h x.isLamp y.isLamp⟩

@[simp] theorem val_lampSum (h : A.Same B) (x : Lamp (G A)) (y : Lamp (G B)) :
    (G.lampSum h x y).val = G.sum h x.val y.val := rfl

theorem isLamp_mul_zero (B : Row C) {x : G A} (hx : IsLamp x) :
    IsLamp (G.mul x (0 : G B)) where
  nonneg := G.mul_zero_zero _ _ ▸ G.mul_mono hx.nonneg le_rfl
  le_one := by rw [← G.mul_zero_zero, ← G.shift_mul]; exact G.mul_mono hx.le_one le_rfl
  tight := by
    rw [← G.mul_zero_zero, ← G.shift_mul, G.gap_mul_left, hx.tight, G.rk_mul, G.rk_mul]
    ring

theorem isLamp_zero_mul (A : Row C) {y : G B} (hy : IsLamp y) :
    IsLamp (G.mul (0 : G A) y) := by
  rw [← G.act_mulComm]; exact G.isLamp_act _ (G.isLamp_mul_zero _ hy)

def lampCyl (B : Row C) (x : Lamp (G A)) : Lamp (G (A * B)) :=
  ⟨_, G.isLamp_mul_zero B x.isLamp⟩

def lampLCyl (A : Row C) (y : Lamp (G B)) : Lamp (G (A * B)) :=
  ⟨_, G.isLamp_zero_mul A y.isLamp⟩

@[simp] theorem val_lampCyl (B : Row C) (x : Lamp (G A)) :
    (G.lampCyl B x).val = G.mul x.val 0 := rfl

@[simp] theorem val_lampLCyl (A : Row C) (y : Lamp (G B)) :
    (G.lampLCyl A y).val = G.mul 0 y.val := rfl

variable [∀ D, LampOK (G D)]

@[simp] theorem rk_lamp_val (x : Lamp (G A)) : rk x.val = rk x := by
  rw [Lamp.rk_val, G.rk_zero, add_zero]

@[simp] theorem rk_lamp_top (A : Row C) : rk (⊤ : Lamp (G A)) = 1 := by
  rw [Lamp.rk_top, G.mass]

@[simp] theorem rk_lampAct (e : A.Iso B) (x : Lamp (G A)) :
    rk (G.lampAct e x) = rk x := by
  rw [← rk_lamp_val, val_lampAct, G.rk_act, rk_lamp_val]

theorem rk_lampSum (h : A.Same B) (x : Lamp (G A)) (y : Lamp (G B)) :
    h.sum.dim * rk (G.lampSum h x y) = A.dim * rk x + B.dim * rk y := by
  rw [← rk_lamp_val, val_lampSum, G.rk_sum, rk_lamp_val, rk_lamp_val]

@[simp] theorem rk_lampCyl (B : Row C) (x : Lamp (G A)) :
    rk (G.lampCyl B x) = rk x := by
  rw [← rk_lamp_val, val_lampCyl, G.rk_mul, rk_lamp_val, G.rk_zero, add_zero]

@[simp] theorem rk_lampLCyl (A : Row C) (y : Lamp (G B)) :
    rk (G.lampLCyl A y) = rk y := by
  rw [← rk_lamp_val, val_lampLCyl, G.rk_mul, rk_lamp_val, G.rk_zero, zero_add]

def lampCylHom (A B : Row C) : RankHom (Lamp (G A)) (Lamp (G (A * B))) where
  toFun := G.lampCyl B
  map_sup' _ _ := Lamp.ext (G.mul_sup_left ..)
  map_inf' _ _ := Lamp.ext (G.mul_inf_left ..)
  map_top' := Lamp.ext ((G.shift_mul ..).trans (by rw [G.mul_zero_zero]; rfl))
  map_bot' := Lamp.ext (G.mul_zero_zero ..)
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := (G.rk_lampCyl _ x).trans (one_mul _).symm

def lampLCylHom (A B : Row C) : RankHom (Lamp (G B)) (Lamp (G (A * B))) where
  toFun := G.lampLCyl A
  map_sup' _ _ := Lamp.ext (G.mul_sup_right ..)
  map_inf' _ _ := Lamp.ext (G.mul_inf_right ..)
  map_top' := Lamp.ext ((G.mul_shift ..).trans (by rw [G.mul_zero_zero]; rfl))
  map_bot' := Lamp.ext (G.mul_zero_zero ..)
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' y := (G.rk_lampLCyl _ y).trans (one_mul _).symm

def lampActHom (e : A.Iso B) : RankHom (Lamp (G A)) (Lamp (G B)) where
  toFun := G.lampAct e
  map_sup' := map_sup _
  map_inf' := map_inf _
  map_top' := map_top _
  map_bot' := map_bot _
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := (G.rk_lampAct e x).trans (one_mul _).symm

@[simp] theorem lampActHom_apply (e : A.Iso B) (x : Lamp (G A)) :
    G.lampActHom e x = G.lampAct e x := rfl

@[simp] theorem lampCylHom_apply (A B : Row C) (x : Lamp (G A)) :
    G.lampCylHom A B x = G.lampCyl B x := rfl

@[simp] theorem lampLCylHom_apply (A B : Row C) (y : Lamp (G B)) :
    G.lampLCylHom A B y = G.lampLCyl A y := rfl

end OAI.NumberTheory.Langlands.LMS
