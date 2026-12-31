module

public import OAI.NumberTheory.Langlands.PlacesDefs
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Absolute values of places

Unlike the absolute value used for finite places in Mathlib, we normalize to
extend the `p`-adic absolute value of `ℚ`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain WithZero WithZeroMulInt
open scoped NNReal

namespace OAI.NumberTheory.Langlands

open Langlands

variable {K : Type} [Field K] [NumberField K]

namespace FinPlace

variable (v : FinPlace K)

/-- Absolute ramification index at a finite place. -/
def absRamIdx : ℕ :=
  multiplicity v.asIdeal (Ideal.span {(v.p.val : 𝓞 K)})

theorem intValuation_p : v.intValuation (v.p.val : 𝓞 K) = exp (- (v.absRamIdx : ℤ)) :=
  v.intValuation_eq_exp_neg_multiplicity (Nat.cast_ne_zero.mpr v.p.property.ne_zero)

theorem absRamIdx_pos : 0 < v.absRamIdx := by
  have h := (v.intValuation_lt_one_iff_mem _).mpr v.p_mem
  simpa only [v.intValuation_p, ← exp_zero, exp_lt_exp, neg_lt_zero, Int.natCast_pos] using h

/-- Inverse absolute value of a uniformizer. -/
def scale : ℝ≥0 := (v.p.val : ℝ≥0) ^ (v.absRamIdx : ℝ)⁻¹

lemma scale_pow : v.scale ^ v.absRamIdx = v.p.val :=
  NNReal.rpow_inv_natCast_pow _ v.absRamIdx_pos.ne'

lemma one_lt_scale : 1 < v.scale :=
  NNReal.one_lt_rpow (by exact_mod_cast v.p.property.one_lt)
    (inv_pos.mpr (by exact_mod_cast v.absRamIdx_pos))

end FinPlace

/-- Absolute value, extending an ordinary or `p`-adic absolute value of `ℚ`. -/
def Place.abv : Place K → AbsoluteValue K ℝ
  | .finite v => v.adicAbv v.one_lt_scale
  | .infinite v => v.val

theorem Place.abv_infinite (v : InfinitePlace K) (x : K) : v.toPlace.abv x = v x := rfl

namespace FinPlace

variable (v : FinPlace K)

theorem isNonarchimedean : IsNonarchimedean v.toPlace.abv :=
  v.isNonarchimedean_adicAbv v.one_lt_scale

lemma abv_eq (x : K) :
    v.toPlace.abv x =
      toNNReal (ne_zero_of_lt v.one_lt_scale) (v.valuation K x) := rfl

theorem abv_p : v.toPlace.abv v.p.val = (v.p.val : ℝ)⁻¹ := by
  rw [abv_eq, ← map_natCast (algebraMap (𝓞 K) K), v.valuation_of_algebraMap, intValuation_p,
    toNNReal_neg_apply _ exp_ne_zero]
  change ↑(v.scale ^ (-(v.absRamIdx : ℤ))) = (v.p.val : ℝ)⁻¹
  rw [zpow_neg, zpow_natCast, scale_pow]
  simp

theorem abv_le_one_iff (x : K) : v.toPlace.abv x ≤ 1 ↔ v.valuation K x ≤ 1 := by
  rw [abv_eq]
  exact toNNReal_le_one_iff v.one_lt_scale

theorem abv_int_le_one (x : 𝓞 K) : v.toPlace.abv x ≤ 1 :=
  v.adicAbv_coe_le_one v.one_lt_scale x

theorem abv_int_lt_one_iff (x : 𝓞 K) : v.toPlace.abv x < 1 ↔ x ∈ v.asIdeal :=
  v.adicAbv_coe_lt_one_iff v.one_lt_scale x

end FinPlace

theorem Place.exists_one_lt_abv (v : Place K) : ∃ x, 1 < v.abv x := by
  cases v with
  | finite v =>
    refine ⟨(v.p.val : K)⁻¹, ?_⟩
    rw [map_inv₀, v.abv_p, inv_inv]
    exact_mod_cast v.p.property.one_lt
  | infinite v =>
    refine ⟨((2 : ℕ) : K), ?_⟩
    rw [abv_infinite, v.map_natCast]
    norm_num

end OAI.NumberTheory.Langlands
