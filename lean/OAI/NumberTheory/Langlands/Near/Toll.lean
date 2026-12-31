module

public import OAI.NumberTheory.Langlands.Near.Stack
public import OAI.NumberTheory.Langlands.Near.Scope
public import OAI.ArithmeticGeometry.Langlands.FF.Witt
import OAI.NumberTheory.Langlands.Tilt.EpsPow
import OAI.ArithmeticGeometry.Langlands.PadicBanachLog
import OAI.ArithmeticGeometry.Langlands.FF.ThetaLog

/-!
# The cost of positive exponents
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.Near

open ArithmeticGeometry.Langlands RingTheory.Langlands

open FF FF.B

variable {p : ℕ} [Fact p.Prime]

private lemma shifted (A : Type) [NormedCommRing A] [NormOneClass A] [NormedAlgebra ℚ_[p] A]
    [CompleteSpace A] {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : A, ‖x - 1‖ ≤ r →
      ∃ y, pLog x = (x-1) * y ∧ ‖y‖ ≤ C := by
  let g (n : ℕ) := ((n+1 : ℕ) : ℝ) * r^n
  have h : Summable g := by
    have hh : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
      simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
        (by rwa [Real.norm_of_nonneg hr])
    simpa only [g, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      hh.add (summable_geometric_of_lt_one hr hr')
  refine ⟨max 1 (∑' n, g n), le_max_left .., fun x hx => ?_⟩
  let f (n : ℕ) := ((n+1 : ℕ) : ℚ_[p])⁻¹ • (1-x)^n
  have b (n) : ‖f n‖ ≤ g n :=
    (norm_smul_le ..).trans (mul_le_mul (norm_padic_inv_natCast_le p _)
      ((norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (by rwa [norm_sub_rev]) _))
      (norm_nonneg _) (by positivity))
  refine ⟨_, ?_, (tsum_of_norm_bounded h.hasSum b).trans (le_max_right ..)⟩
  rw [← ((h.of_norm_bounded b).hasSum.mul_left (x-1)).tsum_eq]
  refine tsum_congr fun n => ?_
  unfold f
  rw [pLogTerm_eq ℚ_[p], pow_succ', ← neg_sub 1 x, neg_mul, mul_smul_comm]

variable [Theory] {I : Region} [I.IsBounded]

lemma short_dvd (x : Glass p I) (hx : ‖x‖ ≤ 1) (n : ℕ) :
    ∃ y, x ^ n - 1 = (x-1) * y ∧ ‖y‖ ≤ 1 := by
  refine ⟨_, (mul_geom_sum ..).symm, ?_⟩
  exact NA.sum_le zero_le_one fun _ _ => tidy_pow hx _

open Scope
variable (p I)

private lemma cofactor :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m →
      ∃ y, ray p I = (hue p I ^ m - 1) * y ∧ ‖y‖ ≤ fee p m * C := by
  have he : hue p I = teich p I (eps p (Cp p)) := by rw [eps_cp]; rfl
  have hq : ‖hue p I - 1‖ < 1 := by rw [he]; exact norm_mu_lt_one
  obtain ⟨C, hC, h⟩ := shifted (p := p) (Glass p I) (norm_nonneg _) hq
  refine ⟨C, hC, fun m hm => ?_⟩
  obtain ⟨z, eq, le⟩ := short_dvd (hue p I) (ice_le ..) m
  obtain ⟨y, hy, hb⟩ := h (hue p I ^ m) (by
    rw [eq]
    exact (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) le))
  refine ⟨(m : ℚ_[p])⁻¹ • y, ?_,
    (norm_smul_le ..).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))⟩
  rw [mul_smul_comm, ← hy, pLog_pow p hq, ← Nat.cast_smul_eq_nsmul ℚ_[p],
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm.ne'), he]
  rfl

theorem toll [Theta] [TLaws] (hi : IsCompact I.carrier) :
    ∃ L, Costs (ray p I) L := by
  obtain ⟨C, hC, h⟩ := cofactor p I
  obtain ⟨s, -, hlo⟩ := hi.exists_isMinOn I.nonempty (continuousOn_gauss (ray p I))
  let c := gauss s (ray p I)
  have hc : 0 < c := gauss_pos _ t_ne_zero
  refine ⟨max 1 (C/c), le_max_left .., t_ne_zero, fun m hm => ?_, fun m hm x => ?_⟩
  · obtain ⟨y, e, -⟩ := h m hm
    exact ⟨y,e⟩
  obtain ⟨y, e, hb⟩ := h m hm
  obtain ⟨r, hr, hr'⟩ := exists_gauss_eq_norm x
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)) (norm_nonneg _))
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hc]
  calc
    _ ≤ gauss r (ray p I * x) := by
      rw [gauss_mul, hr']
      exact mul_le_mul_of_nonneg_right (hlo hr) (norm_nonneg _)
    _ ≤ ‖ray p I * x‖ := gauss_le_norm _ hr
    _ ≤ _ := by
      rw [e, mul_comm _ y, mul_assoc, mul_comm C]
      exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

omit [I.IsBounded] in
lemma ice_injective [WittData] : Function.Injective (ice I (p := p)) := by
  intro x y h
  have e : WittVector.teichmuller p x = WittVector.teichmuller p y :=
    ofWitt_injective (I := I) (by rw [ofWitt_teichmuller, ofWitt_teichmuller]; exact h)
  simpa using congrArg (fun z => z.coeff 0) e

omit [I.IsBounded] in
lemma shade_step (m : ℕ) : shade p I (m+1)^p = shade p I m := by
  rw [shade, shade, ← map_pow]
  congr 1
  apply ext_melt
  intro n
  rw [map_pow, melt_chill, melt_chill, add_right_comm m 1 n]
  simpa only [pow_one] using melt_pow (m+n) 1 (zest p)

namespace Scope
variable {p} (D : Scope p) [Theta]

private lemma disjoint {m i : ℕ} (hi : ¬p^m ∣ i) :
    D.spot (shade p D.I m^i - 1) ≠ 0 := by
  rw [map_sub, map_one, map_pow, shade, spot_ice]
  intro he
  exact hi ((Tilt.val_eps_primitive p m).dvd_of_pow_eq_one i (sub_eq_zero.mp he))

variable [TLaws] [Divisors]

private lemma toll_fraction {L} (h : Costs (ray p D.I) L) (m i : ℕ) (hi : ¬p^m ∣ i) :
    ∃ a, ‖a‖ ≤ L ∧ a * (shade p D.I m^i - 1) = 1 := by
  induction m generalizing i with
  | zero => simp at hi
  | succ m ih =>
    by_cases hd : p ∣ i
    · obtain ⟨j, rfl⟩ := hd
      rw [pow_mul, shade_step]
      apply ih
      exact fun h' => hi (by rw [pow_succ']; exact mul_dvd_mul_left _ h')
    have hp : 0 < i := Nat.pos_of_ne_zero (by rintro rfl; exact hd (dvd_zero _))
    let x := shade p D.I (m+1)^i - 1
    obtain ⟨y, hy, hb⟩ : ∃ y, hue p D.I ^ i - 1 = x * y ∧ ‖y‖ ≤ 1 := by
      rw [← shade_pow p D.I (m+1), pow_right_comm]
      exact short_dvd _ (tidy_pow (ice_le ..) _) _
    obtain ⟨b, eb⟩ : x ∣ ray p D.I := dvd_trans ⟨y, hy⟩ (h.div _ hp)
    have d : D.spot b = 0 := by
      have e := (D.ray_dvd _).mp (dvd_of_eq eb)
      rw [map_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (disjoint D hi)
    obtain ⟨a, rfl⟩ := (D.ray_dvd _).mpr d
    have inv : a * x = 1 := by
      apply mul_left_cancel₀ h.nonzero
      rw [mul_one, ← mul_assoc, mul_comm _ x, ← eb]
    refine ⟨a, (h.gap i hp a).trans ?_, inv⟩
    have co := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd
    rw [hy, mul_comm _ a, ← mul_assoc a, inv, one_mul, fee, norm_inv,
      Padic.norm_natCast_eq_one_iff.mpr co, inv_one, mul_one]
    exact mul_le_of_le_one_right (zero_le_one.trans h.large) hb

variable [WittData]

theorem gaps {L} (h : Costs (ray p D.I) L) : Gaps p D.I L where
  large := h.large
  injective := ice_injective ..
  integer _ hk := ne_zero_of_dvd_ne_zero h.nonzero (h.div _ hk)
  fractional k m i hi hi' := by
    rw [← shade_pow p D.I m, ← pow_mul, ← pow_add]
    refine toll_fraction D h _ _ fun h' => hi'.not_ge (Nat.le_of_dvd hi ?_)
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h'

omit [Theta] [TLaws] [Divisors] in
theorem gaps_view {L} (h : Gaps p D.I L) : Gaps p D.J L where
  large := h.large
  injective := ice_injective ..
  integer k hk := by
    rw [hue, ← D.view_ice, ← map_pow, ← map_one D.view, ← map_sub]
    exact (map_ne_zero_iff _ (res_injective D.sub)).mpr (h.integer k hk)
  fractional k m i hi hi' := by
    obtain ⟨a, hb, e⟩ := h.fractional k m i hi hi'
    refine ⟨D.view a, (norm_res_le a D.sub).trans hb, ?_⟩
    have eq := congrArg D.view e
    rw [hue, shade, map_mul, map_sub, map_mul, map_pow, map_pow,
      view_ice, view_ice, map_one] at eq
    exact eq

end Scope
end OAI.NumberTheory.Langlands.Near
