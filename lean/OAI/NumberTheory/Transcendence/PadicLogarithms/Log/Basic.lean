module
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Log.Approximation
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Existence and uniqueness of the logarithm

The local logarithm extends by Baer's criterion; uniqueness in Cp
uses approximation by balanced powers.
-/

noncomputable section
namespace PadicComplex
open LogTheory

variable {K : Type*} [NormedField K]

section Extension
variable [IsUltrametricDist K]

private def small (K : Type*) [NormedField K] [IsUltrametricDist K] : Subgroup Kˣ where
  carrier := {x | ‖(x : K) - 1‖ < 1}
  mul_mem' := close_mul le_rfl
  inv_mem' {x} hx := by
    show ‖((x⁻¹ : Kˣ) : K) - 1‖ < 1
    rw [Units.val_inv_eq_inv_val]
    exact close_inv le_rfl hx
  one_mem' := by show ‖(1 : K) - 1‖ < 1; simp

private theorem injective_small (t : Kˣ) (ht : ‖(t : K)‖ < 1) :
    Function.Injective
      ((QuotientGroup.mk' (Subgroup.zpowers t)).comp (small K).subtype) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
    ((QuotientGroup.eq_one_iff (N := Subgroup.zpowers t) x.val).mp hx)
  have heq : ‖(x.val : K)‖ = 1 := close_norm x.property
  rw [← hz, Units.val_zpow_eq_zpow_val, norm_zpow] at heq
  have : z = 0 := by
    apply (zpow_right_strictAnti₀ (norm_pos_iff.mpr t.ne_zero) ht).injective
    exact heq.trans (zpow_zero _).symm
  apply Subtype.ext
  rw [← hz, this, zpow_zero]
  rfl


/-- Existence in a complete extension. -/
public theorem exists_log (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [CharZero K] [CompleteSpace K] : ∃ f : K → K, IsLog p f := by
  classical
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let t := Units.mk0 (p : K) hpne
  let q := QuotientGroup.mk' (Subgroup.zpowers t)
  let g : Additive (small K) →+ K := AddMonoidHom.mk'
    (fun x => localLog (x.toMul.val : K))
    (fun x y => localLog_mul p x.toMul.property y.toMul.property)
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible K).extension_property_addMonoidHom
    (M := Additive (small K)) (N := Additive (Kˣ ⧸ Subgroup.zpowers t))
    (MonoidHom.toAdditive (q.comp (small K).subtype))
    (by exact injective_small t (norm_p_lt_one p K)) g
  refine ⟨(fun x => if hx : x ≠ 0 then h (.ofMul (q (Units.mk0 x hx))) else 0), ?_⟩
  constructor
  · simp
  · intro x y hx hy
    rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left (mul_ne_zero hx hy), Units.mk0_mul, map_mul,
      ← map_add]
    rfl
  · have : q t = 1 := (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
    rw [dite_eq_left hpne, this]
    exact h.map_zero
  · intro x hx
    have h' : ‖1+x-1‖ < 1 := by simpa
    rw [dite_eq_left (close_ne h')]
    have he := DFunLike.congr_fun hh (.ofMul ⟨Units.mk0 _ (close_ne h'), h'⟩)
    change h (.ofMul (q (Units.mk0 _ (close_ne h')))) = localLog (1+x) at he
    rw [he]
    exact hasSum_localLog p hx

end Extension

namespace IsLog

variable {p : ℕ} {f : K → K} (hf : IsLog p f)
include hf

public lemma one : f 1 = 0 := by
  simpa using (hf.mul (one_ne_zero : (1 : K) ≠ 0) one_ne_zero)

public lemma pow (x : K) (n : ℕ) : f (x^n) = n * f x := by
  induction n with
  | zero => simp [hf.one]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx, hf.at_zero]
    rw [pow_succ, hf.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

public lemma inv (x : K) : f x⁻¹ = -f x := by
  by_cases hx : x = 0
  · simp [hx, hf.at_zero]
  rw [eq_neg_iff_add_eq_zero, ← hf.mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, hf.one]

public lemma zpow (x : K) (z : ℤ) : f (x^z) = z * f x := by
  cases z using Int.rec with
  | ofNat n => simp [hf.pow]
  | negSucc n => simp [hf.inv, hf.pow]; ring

variable [hp : Fact p.Prime] [CharZero K]

public lemma balanced {x : K} (hx : x ≠ 0) (n : ℕ) (z : ℤ) :
    f (x ^ n * (p : K) ^ z) = n * f x := by
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hf.mul (pow_ne_zero _ hx) (zpow_ne_zero _ hpne), hf.pow, hf.zpow, hf.at_p, mul_zero, add_zero]

/-- Functoriality and uniqueness when the source has approximation. -/
public lemma map {L : Type*} [NormedField L] [CharZero L] {g : L → L}
    (hg : IsLog p g) (hap : Approximation p K) (i : K →+* L) (hi : Isometry i) (x : K) :
    i (f x) = g (i x) := by
  have small {y : K} (hy : ‖y-1‖ < 1) : i (f y) = g (i y) := by
    have h := (hf.series hy).map i hi.continuous
    rw [add_sub_cancel] at h
    simp only [Function.comp_def, map_div₀, map_add, map_mul, map_pow, map_natCast, map_neg,
      map_one] at h
    refine h.unique ?_
    have hy' : ‖i (y-1)‖ < 1 := by rwa [hi.norm_map_of_map_zero (map_zero i)]
    have := hg.series hy'
    rwa [show 1 + i (y-1) = i y by rw [map_sub, map_one, add_sub_cancel]] at this
  by_cases hx : x = 0
  · rw [hx, hf.at_zero, map_zero, hg.at_zero]
  obtain ⟨n, hn, z, hz⟩ := hap 1 zero_lt_one x hx
  have h := small hz
  rw [hf.balanced hx, map_mul, map_mul, map_pow, map_zpow₀, map_natCast, map_natCast,
    hg.balanced ((map_ne_zero i).mpr hx)] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h

public lemma unique (hap : Approximation p K) {g} (hg : IsLog p g) : f = g :=
  funext (hf.map hg hap (.id K) isometry_id)

end IsLog

variable {p : ℕ} [Fact p.Prime]

variable (p) in
public lemma isLog : IsLog p (log : ℂ_[p] → ℂ_[p]) :=
  Classical.epsilon_spec (PadicComplex.exists_log p)

public lemma log_zero : log (0 : ℂ_[p]) = 0 := (isLog p).at_zero

public lemma log_one : log (1 : ℂ_[p]) = 0 := (isLog p).one

public lemma log_p : log (p : ℂ_[p]) = 0 := (isLog p).at_p

public lemma log_mul {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) : log (x*y) = log x + log y :=
  (isLog p).mul hx hy

public lemma log_inv (x : ℂ_[p]) : log x⁻¹ = -log x := (isLog p).inv x

public lemma log_pow (x : ℂ_[p]) (n : ℕ) : log (x^n) = n * log x := (isLog p).pow x n

public lemma log_zpow (x : ℂ_[p]) (z : ℤ) : log (x^z) = z * log x := (isLog p).zpow x z

public lemma hasSum_log {x : ℂ_[p]} (h : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (-1)^n * x^(n+1)/((n : ℂ_[p])+1)) (log (1+x)) :=
  (isLog p).series h
end PadicComplex

namespace Padic
open PadicComplex (IsLog)

variable {p : ℕ} [Fact p.Prime]

variable (p) in
public lemma isLog : IsLog p (log : ℚ_[p] → ℚ_[p]) :=
  Classical.epsilon_spec (PadicComplex.exists_log p)

public lemma log_zero : log (0 : ℚ_[p]) = 0 := (isLog p).at_zero

public lemma log_one : log (1 : ℚ_[p]) = 0 := (isLog p).one

public lemma log_p : log (p : ℚ_[p]) = 0 := (isLog p).at_p

public lemma log_mul {x y : ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) : log (x*y) = log x + log y :=
  (isLog p).mul hx hy

public lemma log_inv (x : ℚ_[p]) : log x⁻¹ = -log x := (isLog p).inv x

public lemma log_pow (x : ℚ_[p]) (n : ℕ) : log (x^n) = n * log x := (isLog p).pow x n

public lemma log_zpow (x : ℚ_[p]) (z : ℤ) : log (x^z) = z * log x := (isLog p).zpow x z

public lemma hasSum_log {x : ℚ_[p]} (h : ‖x‖ < 1) :
    HasSum (fun n : ℕ => (-1)^n * x^(n+1)/((n : ℚ_[p])+1)) (log (1+x)) :=
  (isLog p).series h
end Padic

open PadicComplex PadicComplex.LogTheory

/-- Compatibility of the Qp and Cp logarithms. -/
public lemma PadicComplex.log_algebraMap {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    log (algebraMap ℚ_[p] ℂ_[p] x) = algebraMap ℚ_[p] ℂ_[p] (Padic.log x) := by
  symm
  refine (Padic.isLog p).map (isLog p) (approximation_padics p) _ ?_ x
  refine Isometry.of_dist_eq fun _ _ => ?_
  rw [dist_eq_norm, ← map_sub, norm_algebraMap', dist_eq_norm]

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

public theorem logCorrect : LogCorrect := by
  intro p _
  constructor
  · exact fun f => ⟨fun h => h.unique (approximation_cp p) (isLog p), by rintro rfl; exact isLog p⟩
  · exact fun f => ⟨fun h => h.unique (approximation_padics p) (Padic.isLog p),
      by rintro rfl; exact Padic.isLog p⟩

end OAI.NumberTheory.Transcendence.PadicLogarithms
