module

public import OAI.Yamabe.Index.SymbolSymmetries
public import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.Bundle.Tensors
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Data.Int.Order.Units

namespace OAI

/-!
# Squares of symbol symmetries

Every sign character takes a square to one. Apply this criterion to the
symbol symmetry induced by a smooth gauge.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Index.GaugeSign
open Manifolds Monopole
open scoped Quaternion Yamabe.NormedInstances

public noncomputable section

variable {X : Type} [TopologicalSpace X] [Space X]
  {B : Bundle X SpinGaugeGroup} {u v : X → SpinGaugeGroup} {p q : X → SymbolAction}

lemma isSymbolSymmetry_sectionAction (hu : B.Gauge B ⊤ u) : IsSymbolSymmetry B (sectionAction u) where
  ga := (hu.smoothBundleMap.push SpinGaugeGroup.adGauge).smoothSection
  plus := (hu.smoothBundleMap.push SpinGaugeGroup.pos).smoothSection
  comm x h := by
    apply ContinuousLinearMap.ext; intro a
    change SpinGaugeGroup.pos (u x) (Spinor.scalar h a) = Spinor.scalar h (SpinGaugeGroup.pos (u x) a)
    rw [SpinGaugeGroup.pos_of_rot_eq_one (hu.rotationBundle x), Spinor.gauge_scalar]

namespace IsSymbolSymmetry

lemma one : IsSymbolSymmetry B 1 :=
  map_one sectionAction ▸ isSymbolSymmetry_sectionAction (B := B) (u := 1) Bundle.Gauge.one

lemma mul (hp : IsSymbolSymmetry B p) (hq : IsSymbolSymmetry B q) : IsSymbolSymmetry B (p * q) where
  ga := hp.ga.clm_comp hq.ga
  plus := hp.plus.clm_comp hq.plus
  comm x h := (hp.comm x h).mul_left (hq.comm x h)

lemma add (hp : IsSymbolSymmetry B p) (hq : IsSymbolSymmetry B q) : IsSymbolSymmetry B (p + q) where
  ga := hp.ga.add hq.ga
  plus := hp.plus.add hq.plus
  comm x h := (hp.comm x h).add_left (hq.comm x h)

lemma sub (hp : IsSymbolSymmetry B p) (hq : IsSymbolSymmetry B q) : IsSymbolSymmetry B (p - q) where
  ga := hp.ga.sub hq.ga
  plus := hp.plus.sub hq.plus
  comm x h := (hp.comm x h).sub_left (hq.comm x h)

lemma neg (hp : IsSymbolSymmetry B p) : IsSymbolSymmetry B (-p) where
  ga := hp.ga.neg
  plus := hp.plus.neg
  comm x h := (hp.comm x h).neg_left

lemma smul (hp : IsSymbolSymmetry B p) (r : ℝ) : IsSymbolSymmetry B (r • p) where
  ga := hp.ga.const_smul r
  plus := hp.plus.const_smul r
  comm x h := (hp.comm x h).smul_left r

end IsSymbolSymmetry

@[expose] def symbolEndomorphisms (B : Bundle X SpinGaugeGroup) : Submonoid (X → SymbolAction) where
  carrier := {p | IsSymbolSymmetry B p}
  one_mem' := IsSymbolSymmetry.one
  mul_mem' := IsSymbolSymmetry.mul

/-- Group of invertible symbol symmetries. -/
abbrev SymbolAutomorphisms (B : Bundle X SpinGaugeGroup) := (symbolEndomorphisms B)ˣ

/-- Symbol automorphism coming from a smooth gauge. -/
@[expose] def gaugeAutomorphism (hu : B.Gauge B ⊤ u) : SymbolAutomorphisms B where
  val := ⟨sectionAction u, isSymbolSymmetry_sectionAction hu⟩
  inv := ⟨sectionAction u⁻¹, isSymbolSymmetry_sectionAction hu.inv⟩
  val_inv := Subtype.ext <| show sectionAction u * sectionAction u⁻¹ = 1 by
    rw [← map_mul, mul_inv_cancel, map_one]
  inv_val := Subtype.ext <| show sectionAction u⁻¹ * sectionAction u = 1 by
    rw [← map_mul, inv_mul_cancel, map_one]

lemma gaugeAutomorphism_mul (hu : B.Gauge B ⊤ u) (hv : B.Gauge B ⊤ v) :
    gaugeAutomorphism (hu.mul hv) = gaugeAutomorphism hu * gaugeAutomorphism hv :=
  Units.ext (Subtype.ext (map_mul sectionAction u v))

/-- Square certificate in any monoid. -/
lemma chi_eq_one_of_sq {M : Type*} [Monoid M] (χ : Mˣ →* ℤˣ)
    {p : M} {u : Mˣ} (hsq : p ^ 2 = u) : χ u = 1 := by
  let r := u.ofPow p two_ne_zero hsq
  have : r ^ 2 = u := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hsq)
  rw [← this, map_pow, Int.units_sq]

/-- If the gauge symbol has a pointwise square root by smooth patterns, the sign is +1. -/
theorem chi_gaugeAutomorphism_eq_one_of_sq (hu : B.Gauge B ⊤ u) (hp : IsSymbolSymmetry B p)
    (hsq : p ^ 2 = sectionAction u) (χ : SymbolAutomorphisms B →* ℤˣ) :
    χ (gaugeAutomorphism hu) = 1 :=
  chi_eq_one_of_sq χ (p := ⟨p, hp⟩) (Subtype.ext hsq)

end
end Yamabe.Index.GaugeSign

end OAI
