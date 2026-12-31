module

public import OAI.NumberTheory.Langlands.WDOps
public import OAI.LieTheory.Langlands.EndExp

/-!
# Weil and exponential operators
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WD

open LieTheory.Langlands


open Module
open scoped TensorProduct

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]
variable (D D' : WD k W)

def operator : W ⊕ k → End k D
  | .inl w => D.r.ρ w
  | .inr t => endExp (t • D.N)

theorem add_operator (s t : k) :
    D.operator (.inr (s+t)) = D.operator (.inr s) * D.operator (.inr t) :=
  endExp_add_smul D.nilpotent _ _

theorem zero_operator : D.operator (.inr 0) = 1 := by rw [operator, zero_smul, endExp_zero]

theorem trivial_operator (h : D.N = 0) (t : k) : D.operator (.inr t) = 1 := by
  rw [operator,h,smul_zero,endExp_zero]

theorem unit_operator (i : W ⊕ k) : IsUnit (D.operator i) := by
  cases i with
  | inl w => exact (Group.isUnit w).map D.r.ρ
  | inr t =>
    exact ⟨⟨D.operator (.inr t),D.operator (.inr (-t)),
      by rw [← add_operator, add_neg_cancel, zero_operator],
      by rw [← add_operator, neg_add_cancel, zero_operator]⟩,rfl⟩

theorem endExp_apply {V U : Type} [AddCommGroup V] [AddCommGroup U]
    [Module k V] [Module k U] (f : V →ₗ[k] U)
    {n : End k V} {m : End k U} (hn : IsNilpotent n) (hm : IsNilpotent m)
    (h : ∀ x, f (n x) = m (f x)) (x : V) :
    f (endExp n x) = endExp m (f x) := by
  have hp (i : ℕ) : f ((n^i) x) = (m^i) (f x) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,h,ih]
  let := Module.compHom V (algebraMap ℚ k)
  let := Module.compHom U (algebraMap ℚ k)
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hm
  rw [endExp_eq,endExp_eq,
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left a b) ha),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right a b) hb)]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_rat_smul,hp]

theorem Hom.map_operator {D D' : WD k W}
    (f : D.Hom D') (i : W ⊕ k) (x : D) :
    f (D.operator i x) = D'.operator i (f x) := by
  cases i with
  | inl w => exact f.intertwine w x
  | inr t =>
    refine endExp_apply f.r.toLinearMap (D.nilpotent.smul t) (D'.nilpotent.smul t) ?_ x
    intro z
    change f (t • D.N z) = t • D'.N (f z)
    rw [map_smul,f.map_N]

private theorem tensor_exp {V U : Type} [AddCommGroup V] [AddCommGroup U]
    [Module k V] [Module k U]
    {n : End k V} {m : End k U} (hn : IsNilpotent n) (hm : IsNilpotent m)
    (x : V) (y : U) :
    endExp (n.rTensor U + m.lTensor V) (x ⊗ₜ[k] y) =
      endExp n x ⊗ₜ[k] endExp m y := by
  have a : IsNilpotent (n.rTensor U) := by
    obtain ⟨i,h⟩ := hn
    exact ⟨i,by rw [LinearMap.rTensor_pow,h,LinearMap.rTensor_zero]⟩
  have b : IsNilpotent (m.lTensor V) := by
    obtain ⟨i,h⟩ := hm
    exact ⟨i,by rw [LinearMap.lTensor_pow,h,LinearMap.lTensor_zero]⟩
  have c : Commute (n.rTensor U) (m.lTensor V) := by
    change TensorProduct.map n 1 * TensorProduct.map 1 m =
      TensorProduct.map 1 m * TensorProduct.map n 1
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul,mul_one,one_mul,one_mul,mul_one]
  let := Module.compHom (V ⊗[k] U) (algebraMap ℚ k)
  rw [endExp_eq, IsNilpotent.exp_add_of_commute c a b, ← endExp_eq, ← endExp_eq]
  have e : endExp (m.lTensor V) (x ⊗ₜ[k] y) = x ⊗ₜ[k] endExp m y :=
    (endExp_apply (TensorProduct.mk k V U x) hm b (fun z => by simp) y).symm
  rw [End.mul_apply,e]
  exact (endExp_apply ((TensorProduct.mk k V U).flip (endExp m y)) hn a
    (fun z => by simp) x).symm

theorem operator_tensor (i : W ⊕ k) (x : D) (y : D') :
    (D.tensor D').operator i (x ⊗ₜ[k] y) =
      D.operator i x ⊗ₜ[k] D'.operator i y := by
  cases i with
  | inl w => exact TensorProduct.map_tmul (D.r.ρ w) (D'.r.ρ w) _ _
  | inr t =>
    change endExp (t • (D.N.rTensor D' + D'.N.lTensor D)) (x ⊗ₜ[k] y) = _
    rw [smul_add, ← LinearMap.rTensor_smul, ← LinearMap.lTensor_smul]
    exact tensor_exp (D.nilpotent.smul t) (D'.nilpotent.smul t) x y

end OAI.NumberTheory.Langlands.WD
