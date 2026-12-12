module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineChow

/-!
# Operations on theta frames

Tensoring and pulling back normalized theta frames is compatible
with the corresponding operations on Hermitian forms.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.AGp
open Analytic

variable {k k' : Type} [Field k] [Field k']
    {A B : AGp (Sp k)} {C : AGp (Sp k')}
    {s : (Sp k).pt ℂ} {t : (Sp k').pt ℂ}

lemma expAlg_shift (z : A.Lie s) {v} (hv : v ∈ A.lattice s) :
    A.expAlg s (z+v) = A.expAlg s z := by
  rw [expAlg,map_add,mem_lattice.mp hv,add_zero]
  rfl

lemma expAlg_period {v} (hv : v ∈ A.lattice s) :
    A.expAlg s v = A.expAlg s 0 := by simpa using expAlg_shift 0 hv

namespace Theta

variable {L M : A.alg.X.Line} (T : A.Theta s L) (U : A.Theta s M)

lemma H_smul (a : ℂ) (v w : A.Lie s) :
    T.H (a • v) w = conj a * T.H v w := by
  rw [← T.symm,map_smul,smul_eq_mul,map_mul,T.symm]

def congr (h : L = M) : A.Theta s M where
  H := T.H
  p := T.p
  symm := T.symm
  hol z := h ▸ T.hol z
  zero := T.zero
  shift := T.shift
  abs := T.abs

@[simp] lemma congr_H (h : L = M) : (T.congr h).H = T.H := rfl
@[simp] lemma congr_p (h : L = M) : (T.congr h).p = T.p := rfl

def mul : A.Theta s (L*M) where
  H := T.H + U.H
  p z := T.p z * U.p z
  symm := by simp [T.symm,U.symm]
  zero := by simp [T.zero,U.zero]
  hol z := (T.hol z).mul (U.hol z)
  shift z v hv := by
    simp [T.shift z v hv,U.shift z v hv,expU_add]
    ac_rfl
  abs v hv := by simp [logU_mul,T.abs v hv,U.abs v hv,add_div]

@[simp] lemma mul_H : (T.mul U).H = T.H + U.H := rfl
@[simp] lemma mul_p (z) : (T.mul U).p z = T.p z * U.p z := rfl

def inv : A.Theta s L⁻¹ where
  H := -T.H
  p z := (T.p z)⁻¹
  symm := by simp [T.symm]
  zero := by simp [T.zero]
  hol z := (T.hol z).inv
  shift z v hv := by
    simp [T.shift z v hv]
    ac_rfl
  abs v hv := by simp [T.abs v hv,neg_div]

@[simp] lemma inv_H : T.inv.H = -T.H := rfl
@[simp] lemma inv_p (z) : T.inv.p z = (T.p z)⁻¹ := rfl

def div : A.Theta s (L/M) :=
  (T.mul U.inv).congr (div_eq_mul_inv ..).symm

@[simp] lemma div_H : (T.div U).H = T.H - U.H := by simp [div,sub_eq_add_neg]
@[simp] lemma div_p (z) : (T.div U).p z = T.p z / U.p z := by
  simp [div,div_eq_mul_inv]

def pow (n : ℕ) : A.Theta s (L^n) where
  H := n • T.H
  p z := T.p z ^ n
  symm := by simp [T.symm]
  zero := by simp [T.zero]
  hol z := (T.hol z).pow n
  shift z v hv := by
    simp [T.shift z v hv,mul_pow,nsmul_eq_mul,expU_nat_mul]
  abs v hv := by
    simp [T.abs v hv,nsmul_eq_mul,mul_div_assoc]

@[simp] lemma pow_H (n : ℕ) : (T.pow n).H = n • T.H := rfl
@[simp] lemma pow_p (n : ℕ) (z) : (T.pow n).p z = T.p z ^ n := rfl

variable [ExpTheory]

def one (A : AGp (Sp k)) (s : (Sp k).pt ℂ) : A.Theta s 1 where
  H := 0
  p _ := 1
  symm := by simp
  zero := rfl
  hol z := LineHol.one (hol_expAlg z) regAt_const
  shift := by simp
  abs := by simp

@[simp] lemma one_H : (one A s).H = 0 := rfl
@[simp] lemma one_p (z) : (one A s).p z = 1 := rfl

section along

variable (f : C.alg.X ⟶ A.alg.X) (d : C.Lie t →ₗ[ℂ] A.Lie s)
    (e : ∀ z, f.pt (C.exp t z).val = (A.exp s (d z)).val)

omit [ExpTheory] in
include f e in
lemma lattice_along {v} (hv : v ∈ C.lattice t) : d v ∈ A.lattice s := by
  have ho := e 0
  simp at ho
  have eq := e v
  rw [mem_lattice.mp hv,ho] at eq
  exact mem_lattice.mpr (pt.ext eq.symm)

def along : C.Theta t (f.lineMap L) where
  H := T.H.compl₁₂ (d.restrictScalars ℝ) d
  symm _ _ := T.symm ..
  p z := T.p (d z)
  zero := by rw [map_zero,T.zero]
  hol z := by
    have hd : HolAt d z := regAt_clm d.toContinuousLinearMap
    have h := (T.hol _).comp hd
    exact (LineHol.map_iff f h.hol (hol_expAlg z) e).mpr h
  shift z v hv := by
    rw [map_add,T.shift _ _ (lattice_along f d e hv)]; rfl
  abs _ hv := T.abs _ (lattice_along f d e hv)

@[simp] lemma along_H (v w) :
    (T.along f d e).H v w = T.H (d v) (d w) := rfl
@[simp] lemma along_p (z) :
    (T.along f d e).p z = T.p (d z) := rfl

end along

def pull (f : B ⟶ A) : B.Theta s (f.alg.hom.lineMap L) :=
  T.along _ (f.d s) fun _ => by rw [alg_val,pt_exp]

@[simp] lemma pull_H (f : B ⟶ A) (v w) :
    (T.pull f).H v w = T.H (f.d s v) (f.d s w) := rfl
@[simp] lemma pull_p (f : B ⟶ A) (z) :
    (T.pull f).p z = T.p (f.d s z) := rfl

variable {u : Sp k' ⟶ Sp k} (a : Cart u C A) (e : u.pt t = s)

def back : C.Theta t (a.alg.hom.lineMap L) :=
  T.along _ (a.d e).toLinearMap fun _ => by rw [← a.pt_val e,a.pt_exp]; rfl

@[simp] lemma back_H (v w) :
    (T.back a e).H v w = T.H (a.d e v) (a.d e w) := rfl
@[simp] lemma back_p (z) :
    (T.back a e).p z = T.p (a.d e z) := rfl

end Theta
end OAI.NumberTheory.Transcendence.AGp
