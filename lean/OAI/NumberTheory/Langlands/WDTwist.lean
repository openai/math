module

public import OAI.NumberTheory.Langlands.WDTate
public import OAI.NumberTheory.Langlands.WDCentered
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Complex twists
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {W : Type}
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']

namespace WeilDegree

variable (W) (a b : ℂ)

@[simp] theorem qCpow_zero : qCpow W 0 = 1 := by ext; simp

theorem qCpow_add : qCpow W (a + b) = qCpow W a * qCpow W b := by
  ext; simp [Complex.cpow_add _ _ (cast_q_ne_zero W)]

theorem qCpow_neg : qCpow W (-a) = (qCpow W a)⁻¹ := by ext; simp [Complex.cpow_neg]

theorem qCpow_intCast (i : ℤ) : qCpow W i = qUnit W ℂ ^ i := by ext; simp

theorem qCpow_mul_intCast (i : ℤ) :
    qCpow W (a * i) = qCpow W a ^ i := by ext; simp [Complex.cpow_mul_int]

theorem norm_qCpow : ‖(qCpow W a : ℂ)‖ = (q W : ℝ) ^ a.re := by
  have hp : 0 < (q W : ℝ) := by exact_mod_cast q_pos W
  rw [coe_qCpow, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp]

variable {W}

theorem Compatible.qCpow_pow {f : W' →* W} (hf : Compatible f) (a : ℂ) :
    qCpow W a ^ hf.d = qCpow W' a := by
  ext
  rw [Units.val_pow_eq_pow_val, coe_qCpow, coe_qCpow, hf.q_eq, Nat.cast_pow,
    ← Complex.cpow_nat_mul]
  simpa using Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg (q W)) (hf.d : ℝ) a

end WeilDegree

@[simp] theorem FRep.dim_normTwist (X : FRep ℂ W) (a : ℂ) :
    (X.normTwist a).dim = X.dim := rfl

theorem FRep.normTwist_intCast (X : FRep ℂ W) (i : ℤ) :
    X.normTwist i = X.tateWeil i := by
  rw [normTwist, tateWeil, qCpow_intCast]

theorem WD.twist_intCast (A : WD ℂ W) (i : ℤ) :
    A.twist i = A.tate i := by
  rw [twist, tate, qCpow_intCast]

namespace FRep

variable (X Y : FRep ℂ W) (a b : ℂ)

@[simp] theorem normTwist_zero : X.normTwist 0 = X := by simp [normTwist]

@[simp] theorem normTwist_normTwist : (X.normTwist a).normTwist b = X.normTwist (a + b) := by
  unfold normTwist
  rw [unram_unram, qCpow_add]

theorem normTwist_prod : (X.prod Y).normTwist a = (X.normTwist a).prod (Y.normTwist a) := rfl

theorem tensor_normTwist_normTwist :
    (X.normTwist a).tensor (Y.normTwist b) = (X.tensor Y).normTwist (a + b) := by
  unfold normTwist
  rw [tensor_unram_unram, qCpow_add]

theorem tensor_normTwist : X.tensor (Y.normTwist a) = (X.tensor Y).normTwist a :=
  X.tensor_unram ..

theorem normTwist_tensor : (X.normTwist a).tensor Y = (X.tensor Y).normTwist a :=
  X.unram_tensor ..

theorem dual_normTwist : (X.normTwist a).dual = X.dual.normTwist (-a) := by
  unfold normTwist
  rw [dual_unram, qCpow_neg]

theorem comp_normTwist {f : W' →* W} (hf : Compatible f) :
    (X.normTwist a).comp f = (X.comp f).normTwist a := by
  unfold normTwist
  rw [comp_unram _ _ hf, hf.qCpow_pow]

variable {X Y}

def Hom.normTwist (f : X.Hom Y) : (X.normTwist a).Hom (Y.normTwist a) := f.unram _

@[simp] theorem Hom.normTwist_apply (f : X.Hom Y) (x : X) : f.normTwist a x = f x := rfl

def Equiv.normTwist (e : X.Equiv Y) : (X.normTwist a).Equiv (Y.normTwist a) := e.unram _

@[simp] theorem Equiv.normTwist_apply (e : X.Equiv Y) (x : X) : e.normTwist a x = e x := rfl

theorem Iso.normTwist (h : X.Iso Y) : (X.normTwist a).Iso (Y.normTwist a) := h.unram _

@[simp] theorem iso_normTwist_iff : (X.normTwist a).Iso (Y.normTwist a) ↔ X.Iso Y := iso_unram_iff ..

end FRep

namespace WD

variable (X Y : WD ℂ W) (a b : ℂ)

@[simp] theorem twist_zero : X.twist 0 = X := by simp [twist]

@[simp] theorem twist_twist : (X.twist a).twist b = X.twist (a + b) := by
  unfold twist
  rw [unram_unram, qCpow_add]

theorem twist_prod : (X.prod Y).twist a = (X.twist a).prod (Y.twist a) := rfl

theorem tensor_twist_twist :
    (X.twist a).tensor (Y.twist b) = (X.tensor Y).twist (a + b) := by
  unfold twist
  rw [tensor_unram_unram, qCpow_add]

theorem tensor_twist : X.tensor (Y.twist a) = (X.tensor Y).twist a :=
  X.tensor_unram ..

theorem twist_tensor : (X.twist a).tensor Y = (X.tensor Y).twist a :=
  X.unram_tensor ..

theorem dual_twist : (X.twist a).dual = X.dual.twist (-a) := by
  unfold twist
  rw [dual_unram, qCpow_neg]

theorem comp_twist {f : W' →* W} (hf : Compatible f) :
    (X.twist a).comp f hf = (X.comp f hf).twist a := by
  unfold twist
  rw [comp_unram _ _ hf, hf.qCpow_pow]

variable {X Y}

def Hom.twist (f : X.Hom Y) : (X.twist a).Hom (Y.twist a) := f.unram _

@[simp] theorem Hom.twist_apply (f : X.Hom Y) (x : X) : f.twist a x = f x := rfl

def Equiv.twist (e : X.Equiv Y) : (X.twist a).Equiv (Y.twist a) := e.unram _

@[simp] theorem Equiv.twist_apply (e : X.Equiv Y) (x : X) : e.twist a x = e x := rfl

theorem Iso.twist (h : X.Iso Y) : (X.twist a).Iso (Y.twist a) := h.unram _

@[simp] theorem iso_twist_iff : (X.twist a).Iso (Y.twist a) ↔ X.Iso Y := iso_unram_iff ..

end WD

end OAI.NumberTheory.Langlands
