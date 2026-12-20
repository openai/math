module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Gauss
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Vertical magnitudes on roots of unity

Use the residue field of v (a nonarchimedean absolute value
on ℂ) to see q-power roots become one in residue characteristic q.
Also, roots prime to q stay separate.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open IsLocalRing NNReal
open Nat (Primes)

variable {q : Primes} {v : AbsoluteValue ℂ ℝ}

def nnVal (hv : Reduces v q) : Valuation ℂ ℝ≥0 where
  toFun x := ⟨_, v.nonneg x⟩
  map_zero' := Subtype.ext (map_zero v)
  map_one' := Subtype.ext (map_one v)
  map_mul' _ _ := Subtype.ext (map_mul v _ _)
  map_add_le_max' _ _ := hv.nonarch _ _

def ice (hv : Reduces v q) := (nnVal hv).valuationSubring

lemma mem_ice (hv : Reduces v q) (c) : c ∈ ice hv ↔ v c ≤ 1 := Iff.rfl

lemma ice_zero (hv : Reduces v q) (z : ice hv) :
    IsLocalRing.residue _ z = 0 ↔ v z < 1 :=
  (residue_eq_zero_iff z).trans ((nnVal hv).mem_maximalIdeal_iff _)

lemma ice_eq (hv : Reduces v q) (x y : ice hv) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ v ((x : ℂ) - y) < 1 := by
  rw [← sub_eq_zero, ← map_sub, ice_zero]
  rfl

lemma ice_char (hv : Reduces v q) :
    CharP (ResidueField (ice hv)) q.val := by
  rw [CharP.charP_iff_prime_eq_zero q.prop,
    ← map_natCast (IsLocalRing.residue (ice hv)), ice_zero]
  change v (algebraMap (ice hv) ℂ (q.val : ice hv)) < 1
  rw [map_natCast]
  exact hv.small

lemma ice_qroot (hv : Reduces v q) {m : ℕ} {ζ : ℂ}
    (hζ : ζ ^ (q.val ^ m) = 1) : v (ζ - 1) < 1 := by
  have := ice_char hv
  let x : ice hv := ⟨ζ,(val_root v (pow_ne_zero _ q.prop.ne_zero) hζ).le⟩
  have hx : x ^ (q.val ^ m) = 1 := Subtype.ext hζ
  apply (ice_eq hv x 1).mp
  rw [map_one, ← sub_eq_zero]
  exact eq_zero_of_pow_eq_zero (n := q.val ^ m) (by
    rw [sub_pow_char_pow, one_pow, ← map_pow, hx, map_one, sub_self])

lemma ice_tame (hv : Reduces v q) {m : ℕ} (hm : ¬ q.val ∣ m)
    {ζ : ℂ} (hζ : ζ ^ m = 1) (hn : ζ ≠ 1) : v (1 - ζ) = 1 := by
  have := ice_char hv
  have hm' : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  let x : ice hv := ⟨ζ,(val_root v hm' hζ).le⟩
  have hx : x ^ m = 1 := Subtype.ext hζ
  have e := mul_neg_geom_sum x m
  rw [hx, sub_self, mul_eq_zero] at e
  have hs := e.resolve_left (sub_ne_zero.mpr
    (fun e => hn (congrArg Subtype.val e.symm)))
  apply le_antisymm ((mem_ice hv _).mp (sub_mem (one_mem _) x.prop))
  by_contra! h
  have he : IsLocalRing.residue _ x = 1 := ((ice_eq hv _ _).mpr h).symm.trans (map_one _)
  apply hm
  rw [← CharP.cast_eq_zero_iff (ResidueField (ice hv)) q.val]
  simpa [he] using congrArg (IsLocalRing.residue _) hs

lemma ice_tame_power (hv : Reduces v q) {b m : ℕ} (hb : ¬ q.val ∣ b)
    {ζ : ℂ} (hζ : (ζ ^ m)^b = 1) (hn : ζ ^ m ≠ 1) : v (1 - ζ) = 1 := by
  have hbm : m*b ≠ 0 := mul_ne_zero
    (fun h => hn (by rw [h, pow_zero])) (by rintro rfl; exact hb (dvd_zero _))
  let x : ice hv := ⟨ζ,(val_root v hbm (by rw [pow_mul]; exact hζ)).le⟩
  apply le_antisymm ((mem_ice hv _).mp (sub_mem (one_mem _) x.prop))
  by_contra! h
  have h' : v (1 - ζ^m) < 1 :=
    (ice_eq hv 1 (x^m)).mp (by
      rw [map_pow, ← (ice_eq hv 1 x).mpr h, map_one, one_pow])
  exact h'.ne (ice_tame hv hb hζ hn)

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
