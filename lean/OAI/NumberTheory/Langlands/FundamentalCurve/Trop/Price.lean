module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Principal
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat

/-!
# Positive prices on the tropical lattice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Trop

/-- Positive rational functional on terms annihilating principal terms. -/
structure Price (k R : Type) [Field k] [CommRing R] [Algebra k R] where
  toLinearMap : Trop k R →ₗ[ℚ] ℝ
  nonneg' {D} : 0 ≤ D → 0 ≤ toLinearMap D
  prin_eq' (u : Rˣ) : toLinearMap (prin k u) = 0

namespace Price

variable {k R S : Type} [Field k] [CommRing R] [Algebra k R]
  [CommRing S] [Algebra k S]

instance : FunLike (Price k R) (Trop k R) ℝ where
  coe a := a.toLinearMap
  coe_injective := by
    rintro ⟨a, _⟩ ⟨b, _⟩ h
    have : a = b := DFunLike.coe_injective h
    subst this
    rfl

instance : LinearMapClass (Price k R) ℚ (Trop k R) ℝ where
  map_add a := map_add a.toLinearMap
  map_smulₛₗ a := map_smul a.toLinearMap

@[ext] lemma ext {a b : Price k R} (h : ∀ D, a D = b D) : a = b :=
  DFunLike.ext _ _ h

variable (a : Price k R)

@[simp] lemma toLinearMap_apply (D) : a.toLinearMap D = a D := rfl

lemma nonneg {D} : 0 ≤ D → 0 ≤ a D := a.nonneg'

lemma mono : Monotone a := by
  intro D E h
  have := a.nonneg (sub_nonneg.mpr h)
  rwa [map_sub, sub_nonneg] at this

instance : OrderHomClass (Price k R) (Trop k R) ℝ := ⟨mono⟩

lemma abs_le (D) : |a D| ≤ a |D| :=
  abs_le'.mpr ⟨a.mono (le_abs_self _), by rw [← map_neg]; exact a.mono (neg_le_abs _)⟩

@[simp] lemma prin_eq (u) : a (prin k u) = 0 := a.prin_eq' _

lemma eq_zero {D} (h : D ∈ principals k R) : a D = 0 := by
  obtain ⟨n, hn, u, hu⟩ := h
  apply_fun a at hu
  rw [map_nsmul, prin_eq, nsmul_eq_mul] at hu
  exact (mul_eq_zero.mp hu).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Pullback along a ring map. -/
def comap (a : Price k S) (f : R →ₐ[k] S) : Price k R where
  toLinearMap := a.toLinearMap.comp (map f)
  nonneg' h := a.nonneg ((map_zero (map f)).symm.trans_le (map_mono f h))
  prin_eq' u := by simp

@[simp] lemma comap_apply (a : Price k S) (f : R →ₐ[k] S) (D) :
    a.comap f D = a (map f D) := rfl

end Price

end OAI.NumberTheory.Langlands.FundamentalCurve.Trop
