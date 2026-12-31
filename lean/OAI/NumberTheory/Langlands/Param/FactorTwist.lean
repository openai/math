module

public import OAI.NumberTheory.Langlands.Param.FactorMap
public import OAI.NumberTheory.Langlands.ParamTwist
import OAI.NumberTheory.Langlands.ParamRoots

/-!
# Factors under twisting
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem isUnit_iff (P : Param G) : IsUnit P ↔ P.dim = 1 := by
  constructor
  · intro h
    simpa using h.map dimHom
  · intro hd
    rw [eq_lineUnit_of_dim_eq_one hd, isUnit_iff_exists_inv]
    exact ⟨lineUnit P.detUnit⁻¹, by rw [← lineUnit_mul, mul_inv_cancel, lineUnit_one]⟩

theorem dual_mul_of_dim_one [ContinuousInv G] {P : Param G} (h : P.dim = 1) :
    P.dual * P = 1 := by
  rw [eq_lineUnit_of_dim_eq_one h, dual_lineUnit, ← lineUnit_mul, inv_mul_cancel, lineUnit_one]

section

variable (P Q : Param G) {A : Param G} (h : A.dim = 1)

private def mulEquiv {A : Param G} (h : A.dim = 1) : Param G ≃+ Param G where
  toEquiv := ((isUnit_iff A).mpr h).unit.mulLeft
  map_add' _ _ := mul_add A _ _

include h

theorem simple_mul_left_of_dim_one : (A * P).Simple ↔ P.Simple :=
  simple_equiv (mulEquiv h) P

theorem factors_mul_left_of_dim_one : (A * P).factors = P.factors.map (A * ·) :=
  factors_equiv (mulEquiv h) P

theorem mult_mul_left_of_dim_one : (A * P).mult (A * Q) = P.mult Q :=
  mult_equiv (mulEquiv h) P Q

theorem homDim_mul_left_of_dim_one : (A * P).homDim (A * Q) = P.homDim Q :=
  homDim_equiv (mulEquiv h) P Q

end

variable [HasTime G] (P Q : Param G) (s : ℂ)

@[simp] theorem simple_twist : (P.twist s).Simple ↔ P.Simple :=
  simple_equiv (twistEquiv s) P

@[simp] theorem factors_twist : (P.twist s).factors = P.factors.map (·.twist s) :=
  factors_equiv (twistEquiv s) P

@[simp] theorem mult_twist : (P.twist s).mult (Q.twist s) = P.mult Q :=
  mult_equiv (twistEquiv s) P Q

@[simp] theorem homDim_twist : (P.twist s).homDim (Q.twist s) = P.homDim Q :=
  homDim_equiv (twistEquiv s) P Q

@[simp] theorem twist_le_twist : P.twist s ≤ Q.twist s ↔ P ≤ Q :=
  le_map_iff (twistEquiv s) (fun A => (A.simple_twist s).mpr) (twist_injective s) P Q

end OAI.NumberTheory.Langlands.Param
