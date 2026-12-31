module

public import OAI.NumberTheory.Langlands.WDUnram

/-!
# Tate twists
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']

theorem WeilDegree.Compatible.qUnit_pow {f : W' →* W} (hf : Compatible f) (a : ℤ) :
    (qUnit W k ^ a) ^ hf.d = qUnit W' k ^ a := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have : qUnit W k ^ hf.d = qUnit W' k := by ext; simp [hf.q_eq]
  rw [this]

@[simp] theorem FRep.dim_tateWeil (X : FRep k W) (a : ℤ) :
    (X.tateWeil a).dim = X.dim := rfl

namespace FRep

variable (X Y : FRep k W) (a b : ℤ)

@[simp] theorem tateWeil_zero : X.tateWeil 0 = X := by simp [tateWeil]

@[simp] theorem tateWeil_tateWeil : (X.tateWeil a).tateWeil b = X.tateWeil (a + b) := by
  unfold tateWeil
  rw [unram_unram, zpow_add]

theorem tateWeil_prod : (X.prod Y).tateWeil a = (X.tateWeil a).prod (Y.tateWeil a) := rfl

theorem tensor_tateWeil_tateWeil :
    (X.tateWeil a).tensor (Y.tateWeil b) = (X.tensor Y).tateWeil (a + b) := by
  unfold tateWeil
  rw [tensor_unram_unram, zpow_add]

theorem tensor_tateWeil : X.tensor (Y.tateWeil a) = (X.tensor Y).tateWeil a :=
  X.tensor_unram ..

theorem tateWeil_tensor : (X.tateWeil a).tensor Y = (X.tensor Y).tateWeil a :=
  X.unram_tensor ..

theorem dual_tateWeil : (X.tateWeil a).dual = X.dual.tateWeil (-a) := by
  unfold tateWeil
  rw [dual_unram, zpow_neg]

theorem comp_tateWeil {f : W' →* W} (hf : Compatible f) :
    (X.tateWeil a).comp f = (X.comp f).tateWeil a := by
  unfold tateWeil
  rw [comp_unram _ _ hf, hf.qUnit_pow]

variable {X Y}

def Hom.tateWeil (f : X.Hom Y) : (X.tateWeil a).Hom (Y.tateWeil a) := f.unram _

@[simp] theorem Hom.tateWeil_apply (f : X.Hom Y) (x : X) : f.tateWeil a x = f x := rfl

def Equiv.tateWeil (e : X.Equiv Y) : (X.tateWeil a).Equiv (Y.tateWeil a) := e.unram _

@[simp] theorem Equiv.tateWeil_apply (e : X.Equiv Y) (x : X) : e.tateWeil a x = e x := rfl

theorem Iso.tateWeil (h : X.Iso Y) : (X.tateWeil a).Iso (Y.tateWeil a) := h.unram _

@[simp] theorem iso_tateWeil_iff : (X.tateWeil a).Iso (Y.tateWeil a) ↔ X.Iso Y := iso_unram_iff ..

end FRep

namespace WD

variable (X Y : WD k W) (a b : ℤ)

@[simp] theorem tate_zero : X.tate 0 = X := by simp [tate]

@[simp] theorem tate_tate : (X.tate a).tate b = X.tate (a + b) := by
  unfold tate
  rw [unram_unram, zpow_add]

theorem tate_prod : (X.prod Y).tate a = (X.tate a).prod (Y.tate a) := rfl

theorem tensor_tate_tate :
    (X.tate a).tensor (Y.tate b) = (X.tensor Y).tate (a + b) := by
  unfold tate
  rw [tensor_unram_unram, zpow_add]

theorem tensor_tate : X.tensor (Y.tate a) = (X.tensor Y).tate a :=
  X.tensor_unram ..

theorem tate_tensor : (X.tate a).tensor Y = (X.tensor Y).tate a :=
  X.unram_tensor ..

theorem dual_tate : (X.tate a).dual = X.dual.tate (-a) := by
  unfold tate
  rw [dual_unram, zpow_neg]

theorem comp_tate {f : W' →* W} (hf : Compatible f) :
    (X.tate a).comp f hf = (X.comp f hf).tate a := by
  unfold tate
  rw [comp_unram _ _ hf, hf.qUnit_pow]

variable {X Y}

def Hom.tate (f : X.Hom Y) : (X.tate a).Hom (Y.tate a) := f.unram _

@[simp] theorem Hom.tate_apply (f : X.Hom Y) (x : X) : f.tate a x = f x := rfl

def Equiv.tate (e : X.Equiv Y) : (X.tate a).Equiv (Y.tate a) := e.unram _

@[simp] theorem Equiv.tate_apply (e : X.Equiv Y) (x : X) : e.tate a x = e x := rfl

theorem Iso.tate (h : X.Iso Y) : (X.tate a).Iso (Y.tate a) := h.unram _

@[simp] theorem iso_tate_iff : (X.tate a).Iso (Y.tate a) ↔ X.Iso Y := iso_unram_iff ..

end WD

namespace WD

variable (A : WD k W)

/-- Monodromy power as a morphism with a twist on the source. -/
def monodromy (n : ℕ) : (A.tate n).Hom A :=
  .ofLinear (A.N ^ n)
    (fun g x => by
      change (A.N ^ n) ((A.r.tateWeil n).ρ g x) = A.r.ρ g _
      rw [A.r.tateWeil_apply, map_smul, zpow_natCast, A.relation_power])
    (fun x => by
      change (A.N ^ n) (A.N x) = A.N ((A.N ^ n) x)
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ, pow_succ'])

@[simp] theorem monodromy_apply (n : ℕ) (x : A) :
    A.monodromy n x = (A.N ^ n) x := rfl

theorem relation_power' (g : W) (n : ℕ) (x : A) :
    (A.N ^ n) (A.r.ρ g x) =
      ((q W : k) ^ deg g) ^ (-(n : ℤ)) • A.r.ρ g ((A.N ^ n) x) := by
  rw [A.relation_power, zpow_neg, zpow_natCast, inv_smul_smul₀]
  exact pow_ne_zero _ (zpow_ne_zero _ (cast_q_ne_zero W))

/-- Monodromy power as a morphism with a twist on the target. -/
def monodromy' (n : ℕ) : A.Hom (A.tate (-(n : ℤ))) :=
  .ofLinear (A.N ^ n)
    (fun g x => (A.relation_power' g n x).trans (A.r.tateWeil_apply ..).symm)
    (fun x => (A.monodromy n).map_N x)

@[simp] theorem monodromy'_apply (n : ℕ) (x : A) :
    A.monodromy' n x = (A.N ^ n) x := rfl

end WD

end OAI.NumberTheory.Langlands
