module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic.FieldSimp

/-!
# Fractional part in ℚ_p

Basic construction of the additive map `pfrac` from ℚ_p to ℝ/ℤ,
taking z/pⁿ to z/pⁿ. Kernel the p-adic integers. Note the
**positive** sign convention, for use as a local phase; negate
for the usual finite components of an adelic character.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

variable {p : ℕ} [hp : Fact p.Prime]
local notation "T" => AddCircle (1 : ℝ)

public theorem exists_pfrac_repr (x : ℚ_[p]) :
    ∃ (z : ℤ) (n : ℕ), ‖x - z / (p : ℚ_[p])^n‖ ≤ 1 := by
  have hp₁ : (1:ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖x‖ hp₁
  have hn' : ‖x * (p:ℚ_[p])^n‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast,
        ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hn.le
  obtain ⟨z,hz⟩ := PadicInt.denseRange_intCast.exists_dist_lt ⟨_,hn'⟩
    (norm_pos_iff.mpr (pow_ne_zero n hpp))
  erw [dist_eq_norm, PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_intCast] at hz
  refine ⟨z,n,?_⟩
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (pow_ne_zero n hpp))
  rw [← norm_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero n hpp), one_mul]
  exact hz.le

namespace PfracAux

def R (x : ℚ_[p]) (u : T) : Prop :=
  ∃ (z : ℤ) (n : ℕ), ‖x - z / (p : ℚ_[p])^n‖ ≤ 1 ∧ u = (z / (p:ℝ)^n : ℝ)

theorem exists_R (x : ℚ_[p]) : ∃ u, R x u := by
  obtain ⟨z,n,h⟩ := exists_pfrac_repr x
  exact ⟨_, z, n, h, rfl⟩

variable {x y : ℚ_[p]} {u v : T}

theorem add (hx : R x u) (hy : R y v) : R (x+y) (u+v) := by
  rcases hx with ⟨z,n,hx,rfl⟩
  rcases hy with ⟨w,m,hy,rfl⟩
  refine ⟨z * (p:ℤ)^m + w * (p:ℤ)^n, n + m, ?_, ?_⟩
  · have hp' : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have h := (Padic.nonarchimedean ..).trans (max_le hx hy)
    push_cast
    refine le_trans (le_of_eq (congrArg norm ?_)) h
    rw [pow_add]; field_simp; ring
  · have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    rw [← AddCircle.coe_add]
    congr 1
    push_cast
    rw [pow_add]; field_simp

theorem neg (hx : R x u) : R (-x) (-u) := by
  rcases hx with ⟨z,n,hx,rfl⟩
  refine ⟨-z,n,?_,?_⟩
  · rwa [Int.cast_neg, neg_div, ← neg_sub', norm_neg]
  · rw [Int.cast_neg, neg_div, AddCircle.coe_neg]

theorem zero (hx : R (0:ℚ_[p]) u) : u = 0 := by
  rcases hx with ⟨z,n,hx,rfl⟩
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hp'' : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  rw [zero_sub, norm_neg, norm_div,
    div_le_one (norm_pos_iff.mpr (pow_ne_zero n hp'')), Padic.norm_p_pow,
    Padic.norm_int_le_pow_iff_dvd] at hx
  rcases hx with ⟨w,rfl⟩
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨w,?_⟩
  rw [zsmul_eq_mul, mul_one]
  push_cast
  field_simp

theorem unique (hu : R x u) (hv : R x v) : u = v := by
  have h := add hu (neg hv)
  rw [add_neg_cancel] at h
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact zero h)

end PfracAux

/-- Fractional part; see `pfrac_eq` for the defining property. -/
public def pfrac (p : ℕ) [Fact p.Prime] : ℚ_[p] →+ AddCircle (1 : ℝ) where
  toFun x := (PfracAux.exists_R x).choose
  map_zero' := PfracAux.zero (PfracAux.exists_R _).choose_spec
  map_add' _ _ := PfracAux.unique (PfracAux.exists_R _).choose_spec
    (PfracAux.add (PfracAux.exists_R _).choose_spec (PfracAux.exists_R _).choose_spec)

theorem pfrac_R (x : ℚ_[p]) : PfracAux.R x (pfrac p x) :=
  (PfracAux.exists_R x).choose_spec

public theorem pfrac_eq (x : ℚ_[p]) (z : ℤ) (n : ℕ)
    (h : ‖x - z / (p : ℚ_[p])^n‖ ≤ 1) :
    pfrac p x = (z / (p:ℝ)^n : ℝ) :=
  PfracAux.unique (pfrac_R x) ⟨z,n,h,rfl⟩

public theorem pfrac_eq_zero (x : ℚ_[p]) :
    pfrac p x = 0 ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h ↦ ?_,fun h ↦ by simpa using pfrac_eq x 0 0 (by simpa)⟩
  obtain ⟨z,n,hz⟩ := exists_pfrac_repr x
  rw [pfrac_eq x z n hz, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨w,hw⟩ := h
  rw [zsmul_eq_mul, mul_one, eq_div_iff] at hw -- side goal

  · have : (w : ℚ_[p]) = z / (p : ℚ_[p])^n := by
      have hw' : w * (p:ℤ)^n = z := by exact_mod_cast hw
      apply (eq_div_iff (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))).mpr
      exact_mod_cast hw'
    rw [← this] at hz
    rw [← sub_add_cancel x (w : ℚ_[p])]
    exact (Padic.nonarchimedean ..).trans (max_le hz (Padic.norm_int_le_one _))
  · exact pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)

public theorem norm_pfrac_le (x : ℚ_[p]) : ‖pfrac p x‖ ≤ ‖x‖ := by
  rcases le_total ‖x‖ 1 with h|h
  · rw [(pfrac_eq_zero _).mpr h, norm_zero]
    exact norm_nonneg _
  · exact (AddCircle.norm_le_half_period _ one_ne_zero).trans
      (le_trans (by norm_num) h)

public theorem continuous_pfrac (p : ℕ) [Fact p.Prime] : Continuous (pfrac p) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  exact norm_pfrac_le _

end OAI.NumberTheory.Langlands
