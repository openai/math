module

public import OAI.NumberTheory.Langlands.PeriodRings
public import OAI.ArithmeticGeometry.Langlands.DVRHull
public import OAI.ArithmeticGeometry.Langlands.Cyclo
public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Elementary structure of a period-ring model

This is part of the API for `PeriodRingFacts`. We separate out elementary
properties useful before the full theory (in particular before we have
proved that `BSt` embeds into `BdR`). It also includes the residue map of
`BdRPlus`, which is used by the realization API.

See that file for the plan.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

open Polynomial

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

/-- Evaluation at the log variable. -/
def BSt.eval (p : ℕ) [Fact p.Prime] : (BCris p)[X] →ₐ[BCris p] BSt p :=
  aeval (z p)

/-- Elementary structure. Part of `PeriodRingFacts`. -/
class PeriodRingModel where
  -- The de Rham rings and their residue map.
  theta (p : ℕ) [Fact p.Prime] : BdRPlus p →ₐ[ℚ_[p]] Cp p
  dvr (p : ℕ) [Fact p.Prime] : CompleteDVR (theta p) (BdRPlus.t p)
  fraction (p : ℕ) [Fact p.Prime] : IsFractionRing (BdRPlus p) (BdR p)
  theta_bar {p : ℕ} [Fact p.Prime] (x : QpBar p) :
    theta p (algebraMap _ _ x) = algebraMap _ _ x
  theta_smul {p : ℕ} [Fact p.Prime] (g : Gp p) (x : BdRPlus p) :
    theta p (g • x) = g • theta p x
  smul_bar {p : ℕ} [Fact p.Prime] (g : Gp p) (x : QpBar p) :
    g • algebraMap _ (BdRPlus p) x = algebraMap _ _ (g • x)
  smul_plus {p : ℕ} [Fact p.Prime] (g : Gp p) (x : BdRPlus p) :
    g • algebraMap _ (BdR p) x = algebraMap _ _ (g • x)
  smul_t {p : ℕ} [Fact p.Prime] (g : Gp p) :
    g • BdRPlus.t p = cycloQ _ p g • BdRPlus.t p
  -- Maps, Frobenius (on BCris) are Galois equivariant.
  smul_cris {p : ℕ} [Fact p.Prime] (g : Gp p) (x : BCris p) :
    g • algebraMap _ (BSt p) x = algebraMap _ _ (g • x)
  smul_st {p : ℕ} [Fact p.Prime] (g : Gp p) (x : BSt p) :
    g • algebraMap _ (BdR p) x = algebraMap _ _ (g • x)
  smul_phi {p : ℕ} [Fact p.Prime] (g : Gp p) (x : BCris p) :
    g • BCris.phi p x = BCris.phi p (g • x)
  -- Frobenius and polynomiality.
  phi_cris {p : ℕ} [Fact p.Prime] (x : BCris p) :
    BSt.phi p (algebraMap _ _ x) = algebraMap _ _ (BCris.phi p x)
  eval_bijective (p : ℕ) [Fact p.Prime] : Function.Bijective (BSt.eval p)
  N_mul {p : ℕ} [Fact p.Prime] (x y : BSt p) :
    BSt.N p (x * y) = BSt.N p x * y + x * BSt.N p y
  N_cris {p : ℕ} [Fact p.Prime] (x : BCris p) : BSt.N p (algebraMap _ _ x) = 0
  N_z (p : ℕ) [Fact p.Prime] : BSt.N p (BSt.z p) = -1
  -- Distinguished periods.
  map_t (p : ℕ) [Fact p.Prime] : algebraMap _ (BdR p) (BCris.t p) = BdR.t p
  isUnit_t (p : ℕ) [Fact p.Prime] : IsUnit (BCris.t p)
  phi_t (p : ℕ) [Fact p.Prime] : BCris.phi p (BCris.t p) = p * BCris.t p
  z_integral (p : ℕ) [Fact p.Prime] :
    ∃ x : BdRPlus p, theta p x = 0 ∧ algebraMap _ (BdR p) x = algebraMap _ _ (BSt.z p)
  smul_z {p : ℕ} [Fact p.Prime] (g : Gp p) :
    ∃ c : ℚ_[p], g • BSt.z p = BSt.z p + c • BSt.t p
  phi_z (p : ℕ) [Fact p.Prime] : BSt.phi p (BSt.z p) = p * BSt.z p

attribute [instance] PeriodRingModel.fraction

instance : CharZero (BdR p) := charZero_of_injective_ringHom (algebraMap ℚ_[p] _).injective
instance : CharZero (BdRPlus p) := .of_module (BdR p)
instance : CharZero (BCris p) := .of_module (BdR p)
instance : CharZero (BSt p) := .of_module (BdR p)

variable [PeriodRingModel]

namespace BdRPlus

export PeriodRingModel (theta dvr theta_bar theta_smul smul_bar smul_t)

instance : IsDomain (BdRPlus p) := (dvr p).domain

variable (p)

theorem t_ne_zero : t p ≠ 0 := (dvr p).ne_zero

@[simp] theorem theta_t : theta p (t p) = 0 := (dvr p).vanishes

theorem injective : Function.Injective (algebraMap (BdRPlus p) (BdR p)) :=
  IsFractionRing.injective _ _

end BdRPlus

namespace BCris
export PeriodRingModel (smul_phi map_t isUnit_t phi_t)
end BCris

namespace BSt
export PeriodRingModel
  (smul_cris phi_cris eval_bijective N_mul N_cris N_z z_integral smul_z phi_z)

theorem isUnit_t (p : ℕ) [Fact p.Prime] : IsUnit (t p) :=
  (BCris.isUnit_t p).map _

theorem phi_t (p : ℕ) [Fact p.Prime] : phi p (t p) = p * t p := by
  rw [t, phi_cris, BCris.phi_t, map_mul, map_natCast]

theorem map_t (p : ℕ) [Fact p.Prime] :
    algebraMap _ (BdR p) (t p) = BdR.t p := by
  rw [t, ← IsScalarTower.algebraMap_apply, BCris.map_t]

end BSt

namespace BdR
export PeriodRingModel (smul_plus smul_st)

theorem t_ne_zero (p : ℕ) [Fact p.Prime] : t p ≠ 0 := (BdRPlus.dvr p).map_ne_zero

theorem smul_cris (g : Gp p) (x : BCris p) :
    g • algebraMap _ (BdR p) x = algebraMap _ _ (g • x) := by
  rw [IsScalarTower.algebraMap_apply _ (BSt p), smul_st, BSt.smul_cris,
    ← IsScalarTower.algebraMap_apply]

theorem smul_bar (g : Gp p) (x : QpBar p) :
    g • algebraMap _ (BdR p) x = algebraMap _ _ (g • x) := by
  rw [IsScalarTower.algebraMap_apply _ (BdRPlus p), smul_plus, BdRPlus.smul_bar,
    ← IsScalarTower.algebraMap_apply]

theorem smul_t (g : Gp p) : g • t p = cycloQ _ p g • t p := by
  rw [t, smul_plus, BdRPlus.smul_t]
  exact map_smul (IsScalarTower.toAlgHom ℚ_[p] (BdRPlus p) (BdR p)) _ _

end BdR

theorem BSt.cris_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (algebraMap (BCris p) (BSt p)) := by
  intro x y h
  apply C_injective
  apply (eval_bijective p).injective
  rw [eval, aeval_C, aeval_C]
  exact h

theorem BCris.t_ne_zero (p : ℕ) [Fact p.Prime] : t p ≠ 0 := (isUnit_t p).ne_zero
theorem BSt.t_ne_zero (p : ℕ) [Fact p.Prime] : t p ≠ 0 := (isUnit_t p).ne_zero

end OAI.NumberTheory.Langlands
