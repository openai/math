module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.AffRep
public import OAI.NumberTheory.Transcendence.PadicLogarithms.LogData
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.NumberTheory.Padics.Complex

/-!
# Period, finite-level Galois and splitting data

The period matrix is in the direction from the Betti to de Rham vectors.
Under a finite-place embedding compatible with small p-adic logarithms, we compare
with the split data in which the torus points are all 1.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open Matrix

variable {K : IntermediateField ℚ ℂ} {I B : Type}

/-- Compare to trivial logarithms at a chosen finite-place embedding. -/
structure LogData.Split (L : LogData K I) (p : ℕ) [Fact p.Prime] (n : ℕ) where
  tau : qbar →+* ℂ_[p]
  ell : I → ℂ_[p]
  shift : I → ZMod n
  small (i : I) : ‖ell i‖ < ((p : ℝ) ^ 4)⁻¹
  exp_ell (i : I) : NormedSpace.exp (ell i) = tau (L.alpha i)
  root (i : I) : tau (L.root n i) =
    NormedSpace.exp (ell i / (n : ℂ_[p])) * tau (tateChar n (shift i))
  coprime : n.Coprime p

namespace AffRep

variable [Fintype B] [DecidableEq B] (A : AffRep I B) (L : LogData K I)

def period : GL B ℂ := A.gl tatePeriodUnit L.ell

def gal (n : ℕ) : GK K →* GL B (ZMod n) where
  toFun σ := A.gl (modCyc n σ) (L.kum n σ)
  map_one' := by simp
  map_mul' σ τ := by rw [Subgroup.coe_mul, map_mul, LogData.kum_mul, mul_gl]

theorem gal_apply (n : ℕ) (σ : GK K) :
    A.gal L n σ = A.gl (modCyc n σ) (L.kum n σ) := rfl

theorem isLocallyConstant_gal [Finite I] (n : ℕ) :
    IsLocallyConstant (A.gal L n) := by
  have h := L.isLocallyConstant_kum n
  have h' := isLocallyConstant_modCyc n
  rw [IsLocallyConstant.iff_eventually_eq] at *
  intro σ
  filter_upwards [h σ, (continuous_subtype_val.tendsto σ).eventually (h' σ)] with τ hτ hτ'
  rw [gal_apply, gal_apply, hτ, hτ']

theorem map_gal {n m : ℕ} [NeZero n] (h : m ∣ n) (σ : GK K) :
    GeneralLinearGroup.map (ZMod.castHom h (ZMod m)) (A.gal L n σ) = A.gal L m σ := by
  rw [gal_apply, gal_apply, map_gl]
  congr 1
  · exact Units.ext (cast_modCyc h _)
  · exact funext fun _ => L.cast_kum h _ _

end AffRep

end OAI.NumberTheory.Transcendence.PadicLogarithms
