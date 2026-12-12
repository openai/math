module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeQ
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GAd

/-!
# Holomorphic multipliers (adelic)

Used multiplying adelic quasimodular cusp forms.
Normalization without determinant twist.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane
open scoped MatrixGroups

structure Multiplier (k : ℕ) (f : GLAd → ℍ → ℂ) : Prop where
  smooth : IsLocallyConstant f
  slash : ∀ (γ : GLQr) g z, f (GLQr.ad γ * g) (GLQr.real γ • z) =
    denom (GLQr.real γ) z ^ k * f g z
  regular (g) : Regular (f g)

namespace Multiplier

variable {k j : ℕ} {f g : GLAd → ℍ → ℂ}

theorem translate (hf : Multiplier k f) (x : GLAd) : Multiplier k (fun y => f (y*x)) where
  smooth := hf.smooth.comp_continuous (continuous_id.mul continuous_const)
  slash γ y z := by rw [mul_assoc, hf.slash]
  regular _ := hf.regular _

theorem one : Multiplier 0 1 where
  smooth := .const _
  slash := by simp
  regular _ := .const _

theorem mul (hf : Multiplier k f) (hg : Multiplier j g) : Multiplier (k+j) (f*g) where
  smooth := hf.smooth.mul hg.smooth
  slash γ y z := by simp only [Pi.mul_apply, hf.slash, hg.slash, pow_add]; ring
  regular _ := (hf.regular _).mul (hg.regular _)

theorem smul (hf : Multiplier k f) (c : ℂ) : Multiplier k (c • f) where
  smooth := hf.smooth.comp (c • ·)
  slash γ g z := by simp only [Pi.smul_apply, hf.slash, smul_eq_mul]; ring
  regular _ := (hf.regular _).smul _

theorem prod {ι : Type*} {s : Finset ι} {k : ι → ℕ} {f : ι → GLAd → ℍ → ℂ}
    (h : ∀ i ∈ s, Multiplier (k i) (f i)) :
    Multiplier (∑ i ∈ s, k i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact h.1.mul (ih h.2)

end Multiplier

namespace GLQr

variable {γ : GLQr}

theorem denom_upper (h : γ.val 1 0 = 0) (z : ℂ) :
    denom (real γ) z = (γ.val 1 1 : ℂ) := by
  simp [denom, h]

theorem det_upper (h : γ.val 1 0 = 0) :
    γ.val.det.val = γ.val 0 0 * γ.val 1 1 := by
  change γ.val.val.det = _
  rw [Matrix.det_fin_two, h, mul_zero, sub_zero]

theorem br_ne (h : γ.val 1 0 = 0) : γ.val 1 1 ≠ 0 :=
  (mul_ne_zero_iff.mp ((det_upper h) ▸ γ.val.det.ne_zero)).2

theorem slope_pos (h : γ.val 1 0 = 0) : 0 < γ.val 0 0 / γ.val 1 1 := by
  rw [div_pos_iff, ← mul_pos_iff, ← det_upper h]
  exact γ.property

theorem smul_upper (h : γ.val 1 0 = 0) (z : ℍ) :
    ((real γ • z : ℍ) : ℂ) =
      ((γ.val 0 0 / γ.val 1 1 : ℚ) : ℂ) * z + ((γ.val 0 1 / γ.val 1 1 : ℚ) : ℂ) := by
  rw [coe_smul_of_det_pos (real_pos γ), denom_upper h, num, real_entry, real_entry]
  push_cast
  ring

end GLQr

open GLQr

namespace Multiplier

variable {k : ℕ} {f g : GLAd → ℍ → ℂ}

theorem pull_upper (s : ∀ (γ : GLQr) x z, f (ad γ * x) (real γ • z) =
    denom (real γ) z ^ k * f x z)
    {γ : GLQr} (h : γ.val 1 0 = 0) (x : GLAd) :
    f x = ((γ.val 1 1 : ℂ)⁻¹)^k • (f (ad γ * x) ∘ (real γ • ·)) := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul, Function.comp_apply, s, denom_upper h, inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ (Rat.cast_ne_zero.mpr (br_ne h)))]

/-- Adelization from a family indexed by K. -/
class Extension : Prop where
  upper (x : GLAd) : ∃ γ : GLQr, γ.val 1 0 = 0 ∧ ad γ * x ∈ GLAd.K
  extend (k : ℕ) (F : GLAd.K → ℍ → ℂ)
    (smooth : IsLocallyConstant F) (regular : ∀ x, Regular (F x))
    (slash : ∀ (γ : SL(2, ℤ)) (x y : GLAd.K), y.val = ad (sl γ) * x.val →
      ∀ z : ℍ, F y (γ • z) = denom γ z ^ k * F x z) :
    ∃ f, Multiplier k f ∧ ∀ x : GLAd.K, f x.val = F x

variable [Extension]

/-- Equality on K suffices by covariance. -/
theorem ext (hf : Multiplier k f) (hg : Multiplier k g)
    (eq : ∀ x ∈ GLAd.K, f x = g x) : f = g := by
  funext x
  obtain ⟨γ,h,hy⟩ := Extension.upper x
  rw [pull_upper hf.slash h x, pull_upper hg.slash h x, eq _ hy]

theorem right (hf : Multiplier k f) (b : GLAd) (c : ℂ)
    (eq : ∀ x ∈ GLAd.K, f (x*b) = c • f x) (x : GLAd) :
    f (x*b) = c • f x :=
  congrFun ((hf.translate b).ext (hf.smul c) eq) x

/-- Transfer coefficients to K, with a p-unit scaling and root of unity. -/
theorem Q_transfer (hf : Multiplier k f) (p : Nat.Primes) (x : GLAd)
    (hx : x p ∈ GLq.K p) (r : ℚ) :
    ∃ (y : GLAd.K) (d r' : ℚ) (ζ : ℂ) (n : ℕ),
      ‖(d : ℚ_[p])‖ = 1 ∧ n ≠ 0 ∧ ζ^n = 1 ∧
      (r = 0 ↔ r' = 0) ∧ (r = 0 → ζ = 1) ∧
      Q r (f x) = d^k * (Q r' (f y.val) * ζ) := by
  obtain ⟨γ,h,hy⟩ := Extension.upper x
  let a := γ.val 0 0 / γ.val 1 1
  have ha : 0 < a := slope_pos h
  let e := (r / a) * (γ.val 0 1 / γ.val 1 1)
  refine ⟨⟨_,hy⟩,(γ.val 1 1)⁻¹,r/a,Complex.exp (2 * Real.pi * Complex.I * e),
    e.den, ?_, e.den_nz, ?_, by simp [ha.ne'], by simp +contextual [e], ?_⟩
  · have hγ : ad γ p ∈ GLq.K p :=
      ((GLq.K p).mul_mem_cancel_right hx).mp ((GLAd.mem_K _).mp hy p)
    obtain ⟨hb,hd⟩ := (GLq.mem_K _ _).mp hγ
    simp only [ad_entry] at hb
    rw [← GLAd.det_apply, det_ad, Ifd.val_rat, det_upper h, Rat.cast_mul, norm_mul] at hd
    rw [Rat.cast_inv, norm_inv, inv_eq_one]
    exact (hb 1 1).antisymm (hd ▸ mul_le_of_le_one_left (norm_nonneg _) (hb 0 0))
  · rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨e.num, ?_⟩
    rw [mul_left_comm, show (e.den:ℂ) * (e:ℂ) = e.num by exact_mod_cast e.den_mul_eq_num,
      mul_comm]
  · rw [pull_upper hf.slash h x, map_smul, smul_eq_mul, Rat.cast_inv,
      (hf.regular _).Q_affine _ ha _ _ (smul_upper h)]
    rw [mul_assoc (2 * Real.pi * Complex.I), ← Rat.cast_mul]

end Multiplier
end OAI.NumberTheory.Transcendence.Modularity
