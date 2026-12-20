module

public import OAI.NumberTheory.RankCircuits.XL.North.Pole
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Padics.Hensel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open North
open scoped Classical

/-! The near-1 square root used in raising weight to two at three. -/

def trio : Nat.Primes := ⟨3,by decide⟩

lemma tiny_units : ∀ x : ZMod trio, x ≠ 0 → x = 1 ∨ x = -1 := by decide

def tee : DirichletCharacter ℤ trio where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else -1
  map_one' := by simp
  map_mul' := by
    -- finite
    decide
  map_nonunit' := by
    intro x hx; rw [isUnit_iff_ne_zero, not_not] at hx; simp [hx]

@[simp] lemma tee_neg : tee (-1) = -1 := by decide

lemma tee_sq {x : ZMod trio} (hx : x ≠ 0) : tee x ^ 2 = 1 := by
  rcases tiny_units x hx with rfl|rfl
  · simp
  rw [tee_neg]; simp

lemma tee_reduces : ∀ x : ZMod trio, (tee x : ZMod trio) = x := by decide

def ω : DirichletCharacter ℂ trio := tee.ringHomComp (Int.castRingHom ℂ)

lemma ω_apply (x : ZMod trio) : ω x = tee x := rfl

@[simp] lemma ω_neg : ω (-1) = -1 := by rw [ω_apply, tee_neg]; simp

lemma ω_sq {x : ZMod trio} (hx : x ≠ 0) : ω x ^ 2 = 1 := by
  rw [ω_apply, ← Int.cast_pow, tee_sq hx, Int.cast_one]

open PadicInt

lemma residue_ne_iff {p : Nat.Primes} {x : ℤ_[p]} :
    toZMod x ≠ 0 ↔ IsUnit x := by
  rw [ne_eq, ← RingHom.mem_ker, ker_toZMod]
  exact not_not

lemma residue_zero_iff {p : Nat.Primes} {x : ℤ_[p]} :
    toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← not_ne_iff, residue_ne_iff, isUnit_iff]
  exact ⟨lt_of_le_of_ne (norm_le_one _),ne_of_lt⟩

open Polynomial in
lemma trio_sqrt {x : ℤ_[trio]} (hx : toZMod x = 1) :
    ∃ y : ℤ_[trio], toZMod y = 1 ∧ y ^ 2 = x := by
  let P := X ^ 2 - C x
  have d : ‖aeval (1 : ℤ_[trio]) (derivative P)‖ = 1 := by
    rw [← PadicInt.isUnit_iff,← residue_ne_iff]
    norm_num [P]
    rw [map_ofNat]
    decide
  obtain ⟨y,hy,hy',_⟩ := hensels_lemma (F := P) (a := (1 : ℤ_[trio])) (by
    rw [d,one_pow,← residue_zero_iff]
    simp [P,hx])
  rw [d,← residue_zero_iff,map_sub,map_one,sub_eq_zero] at hy'
  exact ⟨y,hy',by simpa [P,sub_eq_zero] using hy⟩

lemma trio_norm {x y : ℤ_[trio]} (hx : toZMod x = 1) (hy : toZMod y = 1) :
    ‖x ^ 2 - y ^ 2‖ = ‖x - y‖ := by
  have : ‖x+y‖ = 1 := by
    rw [← isUnit_iff,← residue_ne_iff,map_add,hx,hy]
    decide
  rw [sq_sub_sq,norm_mul,this,one_mul]

lemma trio_sq_inj {x y : ℤ_[trio]} (hx : toZMod x = 1) (hy : toZMod y = 1)
    (h : x ^ 2 = y ^ 2) : x = y := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← trio_norm hx hy,h]
  simp

lemma tiny_sq {x : ZMod trio} (hx : x ≠ 0) : x^2=1 := by
  rcases tiny_units x hx with rfl|rfl <;> simp

private lemma tri_mk (x : ℤ_[trio]) :
    ∃ y : ℤ_[trio], (if IsUnit x then toZMod y = 1 else y = 0) ∧
      y ^ 2 = tee (toZMod x) * x := by
  split_ifs with h
  · apply trio_sqrt; rw [map_mul,map_intCast,tee_reduces]
    simpa [sq] using tiny_sq (residue_ne_iff.mpr h)
  · rw [← residue_ne_iff,not_ne_iff] at h
    exact ⟨0,rfl,by rw [h,show tee 0 = 0 by decide]; simp⟩

private def half (x : ℤ_[trio]) := (tri_mk x).choose

private lemma half_good {x} (hx : IsUnit x) : toZMod (half x) = 1 :=
  by simpa only [half,ite_eq_left hx] using (tri_mk x).choose_spec.1

private lemma half_bad {x} (hx : ¬ IsUnit x) : half x = 0 :=
  by simpa only [half,ite_eq_right hx] using (tri_mk x).choose_spec.1

private lemma half_sq (x) : half x ^ 2 = tee (toZMod x) * x :=
  (tri_mk x).choose_spec.2

@[no_expose] def uh : ℤ_[trio] →* ℤ_[trio] where
  toFun := half
  map_one' := trio_sq_inj (half_good isUnit_one) (map_one _) (by rw [half_sq]; simp)
  map_mul' x y := by
    by_cases h : IsUnit (x*y)
    · apply trio_sq_inj (half_good h)
      · rw [IsUnit.mul_iff] at h
        rw [map_mul,half_good h.1, half_good h.2,one_mul]
      rw [mul_pow,half_sq,half_sq,half_sq,map_mul,map_mul, Int.cast_mul]; ring
    · rw [half_bad h]
      rw [IsUnit.mul_iff,not_and_or] at h
      rcases h with h|h <;> simp [half_bad h]

lemma uh_red {x} (hx : IsUnit x) : toZMod (uh x) = 1 := half_good hx

lemma uh_bad {x} (hx : ¬ IsUnit x) : uh x = 0 := half_bad hx

lemma uh_sq (x) : uh x ^ 2 = tee (toZMod x) * x := half_sq x

lemma uh_lipschitz (x y) : dist (uh x) (uh y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  by_cases h : ‖x-y‖ < 1
  · rw [← residue_zero_iff,map_sub, sub_eq_zero] at h
    have e : IsUnit x ↔ IsUnit y := by rw [← residue_ne_iff,← residue_ne_iff,h]
    by_cases hx : IsUnit x
    · rw [← trio_norm (uh_red hx) (uh_red (e.mp hx)), uh_sq,uh_sq,h,← mul_sub,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_le_one _)
    · rw [uh_bad hx,uh_bad (mt e.mpr hx)]
      simp
  · exact (norm_le_one _).trans (le_of_not_gt h)

lemma continuous_uh : Continuous uh :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y ↦ by simpa using uh_lipschitz x y)).continuous
