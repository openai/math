module

public import OAI.NumberTheory.Langlands.WD.TwistChar

/-!
# Unramified twists
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {k W : Type} [Field k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

namespace WeilDegree

variable (W) (a b : kˣ)

@[simp] theorem unramChar_one : unramChar W (1 : kˣ) = 1 := by ext; simp

theorem unramChar_mul : unramChar W (a * b) = unramChar W a * unramChar W b := by
  ext; simp [mul_zpow]

theorem unramChar_inv : unramChar W a⁻¹ = FRep.invChar (unramChar W a) := by
  ext g
  change _ = unramChar W a g⁻¹
  rw [unramChar_apply, unramChar_apply, deg_inv, zpow_neg, Units.val_inv_eq_inv_val, inv_zpow]

theorem Compatible.unramChar {W W' : Type}
    [Group W] [TopologicalSpace W] [WeilDegree W]
    [Group W'] [TopologicalSpace W'] [WeilDegree W']
    {f : W' →* W} (hf : Compatible f) (a : kˣ) :
    (unramChar W a).comp f = unramChar W' (a ^ hf.d) := by
  ext g
  rw [MonoidHom.comp_apply, unramChar_apply, unramChar_apply, hf.deg_eq, zpow_mul,
    zpow_natCast, Units.val_pow_eq_pow_val]

end WeilDegree

namespace FRep

variable (X Y : FRep k W) (a b : kˣ)

@[simp] theorem dim_unram : (X.unram a).dim = X.dim := rfl

@[simp] theorem char_unram (g : W) :
    (X.unram a).char g = (a : k) ^ deg g * X.char g :=
  X.char_twist _ g

@[simp] theorem unram_one : X.unram 1 = X := by rw [unram, unramChar_one, twist_one]

@[simp] theorem unram_unram : (X.unram a).unram b = X.unram (a * b) := by
  unfold unram
  rw [twist_twist, unramChar_mul, mul_comm]

theorem unram_prod : (X.prod Y).unram a = (X.unram a).prod (Y.unram a) := rfl

theorem unram_pi {ι : Type} [Finite ι] (X : ι → FRep k W) (a : kˣ) :
    (pi X).unram a = pi fun i => (X i).unram a := rfl

@[simp] theorem unram_zero : (0 : FRep k W).unram a = 0 := twist_zero _

theorem tensor_unram_unram :
    (X.unram a).tensor (Y.unram b) = (X.tensor Y).unram (a * b) := by
  unfold unram
  rw [tensor_twist_twist, unramChar_mul]

theorem tensor_unram : X.tensor (Y.unram a) = (X.tensor Y).unram a := X.tensor_twist ..

theorem unram_tensor : (X.unram a).tensor Y = (X.tensor Y).unram a := X.twist_tensor ..

theorem dual_unram : (X.unram a).dual = X.dual.unram a⁻¹ := by
  rw [unram, dual_twist, unram, unramChar_inv]

theorem comp_unram {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
    {f : W' →* W} (hf : Compatible f) :
    (X.unram a).comp f = (X.comp f).unram (a ^ hf.d) := by
  unfold unram
  rw [comp_twist, hf.unramChar]

variable {X Y}

def Hom.unram (f : X.Hom Y) : (X.unram a).Hom (Y.unram a) := f.twist _

@[simp] theorem Hom.unram_apply (f : X.Hom Y) (x : X) : f.unram a x = f x := rfl

def Equiv.unram (e : X.Equiv Y) : (X.unram a).Equiv (Y.unram a) := e.twist _

@[simp] theorem Equiv.unram_apply (e : X.Equiv Y) (x : X) : e.unram a x = e x := rfl

theorem Iso.unram (h : X.Iso Y) : (X.unram a).Iso (Y.unram a) := h.twist _

@[simp] theorem iso_unram_iff : (X.unram a).Iso (Y.unram a) ↔ X.Iso Y :=
  ⟨fun h => by simpa only [unram_unram, mul_inv_cancel, unram_one] using h.unram a⁻¹, Iso.unram a⟩

end FRep

namespace WD

variable [CharZero k] (A B : WD k W) (a b : kˣ)

@[simp] theorem unram_one : A.unram 1 = A :=
  ext_r (FRep.unram_one A.r) HEq.rfl

@[simp] theorem unram_unram : (A.unram a).unram b = A.unram (a * b) :=
  ext_r (FRep.unram_unram A.r a b) HEq.rfl

theorem unram_prod : (A.prod B).unram a = (A.unram a).prod (B.unram a) := rfl

theorem unram_pi {ι : Type} [Finite ι] (X : ι → WD k W) (a : kˣ) :
    (pi X).unram a = pi fun i => (X i).unram a := rfl

@[simp] theorem unram_zero : (0 : WD k W).unram a = 0 := twistChar_zero ..

theorem tensor_unram_unram :
    (A.unram a).tensor (B.unram b) = (A.tensor B).unram (a * b) :=
  ext_r (FRep.tensor_unram_unram A.r B.r a b) HEq.rfl

theorem tensor_unram : A.tensor (B.unram a) = (A.tensor B).unram a := A.tensor_twistChar ..

theorem unram_tensor : (A.unram a).tensor B = (A.tensor B).unram a := A.twistChar_tensor ..

theorem dual_unram : (A.unram a).dual = A.dual.unram a⁻¹ :=
  ext_r (FRep.dual_unram A.r a) HEq.rfl

theorem comp_unram {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
    {f : W' →* W} (hf : Compatible f) :
    (A.unram a).comp f hf = (A.comp f hf).unram (a ^ hf.d) :=
  ext_r (FRep.comp_unram A.r a hf) HEq.rfl

variable {A B}

def Hom.unram (f : A.Hom B) : (A.unram a).Hom (B.unram a) := f.twistChar ..

@[simp] theorem Hom.unram_apply (f : A.Hom B) (x : A) : f.unram a x = f x := rfl

def Equiv.unram (e : A.Equiv B) : (A.unram a).Equiv (B.unram a) := e.twistChar ..

@[simp] theorem Equiv.unram_apply (e : A.Equiv B) (x : A) : e.unram a x = e x := rfl

theorem Iso.unram (h : A.Iso B) : (A.unram a).Iso (B.unram a) := h.twistChar ..

@[simp] theorem iso_unram_iff : (A.unram a).Iso (B.unram a) ↔ A.Iso B :=
  iso_twistChar_iff ..

end WD

end OAI.NumberTheory.Langlands
