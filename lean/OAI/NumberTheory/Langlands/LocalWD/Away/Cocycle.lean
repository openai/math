module

public import OAI.NumberTheory.Langlands.LocalWD.Away.Realizes
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Norm-character cocycles on Weil groups
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Away

open Filter Topology WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

def Cocycle (c : W → k) : Prop :=
  ∀ g h, c (g * h) = c g + normChar W k g * c h

variable {c : W → k}

theorem IsParameter.cocycle (hc : IsParameter c) : Cocycle c := hc.mul

theorem Cocycle.vanish (hc : Cocycle c) (he : ∀ᶠ w in 𝓝 (1 : W), c w = 0)
    (w : W) (hw : deg w = 0) : c w = 0 := by
  have hp (n : ℕ) : c (w ^ n) = n * c w := by
    induction n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      simpa using (hc 1 1).symm
    | succ n ih =>
      rw [pow_succ', hc, normChar_apply, hw, zpow_zero, one_mul, ih, Nat.cast_succ]
      ring
  let w' : inertia W := ⟨w, hw⟩
  have : ∃ᶠ n : ℕ in atTop, c (w ^ n) = 0 :=
    (mapClusterPt_one_atTop_pow w').frequently (continuous_subtype_val.continuousAt he)
  obtain ⟨n, hn, hn'⟩ := (this.and_eventually (eventually_gt_atTop 0)).exists
  exact (mul_eq_zero.mp ((hp n).symm.trans hn)).resolve_left (Nat.cast_ne_zero.mpr hn'.ne')

theorem Cocycle.cross (hc : Cocycle c) (he : ∀ᶠ w in 𝓝 (1 : W), c w = 0) (g h : W) :
    c g * (normChar W k h - 1) = c h * (normChar W k g - 1) := by
  have hd : deg (h * g / (g * h)) = 0 := by rw [deg_div, deg_mul, deg_mul, add_comm, sub_self]
  have hh := hc (h * g / (g * h)) (g * h)
  rw [div_mul_cancel, hc.vanish he _ hd, zero_add, normChar_apply, hd, zpow_zero, one_mul,
    hc h g, hc g h] at hh
  linear_combination hh

theorem Cocycle.coboundary (hc : Cocycle c) (he : ∀ᶠ w in 𝓝 (1 : W), c w = 0) :
    ∃ a : k, ∀ g, c g = a * (normChar W k g - 1) := by
  have hne : normChar W k (frob W) - 1 ≠ 0 := by
    rw [normChar_apply, deg_frob, zpow_one, sub_ne_zero]
    exact_mod_cast (one_lt_q (W := W)).ne'
  refine ⟨c (frob W) / (normChar W k (frob W) - 1), fun g => ?_⟩
  rw [div_mul_eq_mul_div]
  exact (eq_div_iff hne).mpr (hc.cross he g (frob W))

end OAI.NumberTheory.Langlands.LocalWD.Away
