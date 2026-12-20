module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Drip
public import OAI.NumberTheory.RankCircuits.XL.Seed.Mirror
public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Mellin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Zeta Real MeasureTheory
open scoped ComplexConjugate

variable (K : Type) [Field K] [NumberField K]

def slots := Fintype.card (InfinitePlace K)

lemma slots_pos : 0 < slots K := Fintype.card_pos

lemma slots_double [IsTotallyComplex K] : slots K * 2 = deg K := by
  rw [deg, ← InfinitePlace.sum_mult_eq]
  simp [IsTotallyComplex.mult_eq, slots]

variable {K}

lemma countable_D : Countable (D K) := by
  have h : Countable (V K) := Set.countable_univ_iff.mp
    ((Set.countable_iUnion (fun p ↦ (above K p).countable_toSet)).mono
      (fun v _ ↦ Set.mem_iUnion.mpr ⟨v.p, mem_above.mpr rfl⟩))
  unfold D
  infer_instance

lemma pt_weigh {f : Point K → ℂ} (mf : Measurable f)
    {a : Y K → ℂ} (ha : Integrable a)
    {c : D K → ℂ} {C : ℂ} (hc : HasSum c C)
    (he : ∀ J t, f (pt J t) = a t * c J) :
    Integrable f Point.vol ∧ (∫ p, f p ∂Point.vol) = (∫ t, a t) * C := by
  rw [vol_pt]
  have : Countable (D K) := countable_D
  have h : Integrable f (Measure.sum (fun J ↦ volume.map (pt J))) := by
    refine integrable_sum_measure (fun J ↦
      (integrable_map_measure mf.aestronglyMeasurable (pt_meas J).aemeasurable).mpr
        (by simpa [Function.comp_def, he] using ha.mul_const (c J))) ?_
    simp_rw [integral_map (pt_meas _).aemeasurable mf.norm.aestronglyMeasurable, he, norm_mul,
      integral_mul_const]
    exact hc.summable.norm.mul_left _
  refine ⟨h, ?_⟩
  rw [integral_sum_measure h]
  simp_rw [integral_map (pt_meas _).aemeasurable mf.aestronglyMeasurable,
    he, integral_mul_const, tsum_mul_left, hc.tsum_eq]

def fringe (s : ℝ) (t : Y K) := exp (s * sumArch t) * Point.weight t

variable [IsTotallyComplex K]

/-- Cf. Zeta.Mellin. -/
lemma fringe_int {s : ℝ} (hs : 0 < s) :
    (∫ t : Y K, (fringe s t : ℂ)) = diskGamma s ^ slots K / 2 ^ slots K := by
  have cell (t : Y K) : fringe s t =
      ∏ w, exp (2*s*t w - (2*π)*(exp (t w))^2) := by
    rw [fringe, Point.weight, ← exp_add, ← exp_sum, sumArch, sumArch,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [IsTotallyComplex.mult_eq]; push_cast; ring
  rw [integral_complex_ofReal]
  simp_rw [cell]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun (_ : InfinitePlace K) x ↦ exp (2*s*x - (2*π)*(exp x)^2)),
    Finset.prod_const, Finset.card_univ, log_integral hs (by positivity),
    diskGamma, Seed.wave, slots, ← div_pow]
  push_cast
  rw [neg_mul, mul_neg]
  rw [Complex.Gamma_ofReal]

namespace Hecke
variable (H : Hecke K)

def lambda := completed H.echo (slots K) H.cond

lemma total {s : ℝ} (hs : 1 < s) :
    Integrable (H.rain (fun r ↦ wave r s)) Point.vol ∧
    (∫ p, H.rain (fun r ↦ wave r s) p ∂Point.vol) = H.lambda s / 2 ^ slots K := by
  have pos : 0 < s := one_pos.trans hs
  have hi : Integrable (fun t : Y K ↦ (fringe s t : ℂ)) := by
    by_contra nh
    exact div_ne_zero (pow_ne_zero _ (diskGamma_ne (s := s) pos)) (pow_ne_zero _ (by norm_num))
      ((fringe_int pos).symm.trans (integral_undef nh))
  have h := pt_weigh
    (H.rain_meas (g := fun r ↦ wave r s) (by unfold Seed.wave; fun_prop)) hi
    (((Equiv.neg (D K)).hasSum_iff.mpr
      (Paint.hasSum H.F.bad H.χ (s := s) hs)).mul_left (scale H.cond s))
    (fun J t ↦ by
      simp only [rain,b_pt,drip,pj_pt,pt_y,fringe,Function.comp_apply,
        show Equiv.neg _ J = -J from rfl,D.ln_neg,wave_add]
      rw [Complex.ofReal_neg,neg_mul_neg,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_mul]
      unfold scale Seed.wave; ring)
  rw [fringe_int pos] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [lambda,completed,echo,zpow_natCast]; ring

lemma unit : ‖H.root‖ = 1 :=
  H.rain_unit (g := fun r ↦ wave r ((2:ℝ):ℂ)) (by unfold Seed.wave; fun_prop) (by
    rw [(H.total (by norm_num : (1:ℝ) < 2)).2]
    exact div_ne_zero (completed_ne _ _ _ (by norm_num)) (pow_ne_zero _ (by norm_num)))

omit [IsTotallyComplex K] in
lemma drip_base (p : Point K) :
    (0 : Hecke K).drip p = p.W.toReal ∧ p.W ≠ ⊤ := by
  induction p using pt_rec
  rename_i J t
  have hj : 1 ≤ J.fi ↔ 0 ≤ -J := by rw [← D.fi_zero,D.fi_le,neg_nonneg]
  simp [drip, Point.W, pt, pj, hj, Paint.ink, Paint.val, Away]
  split <;> simp [ENNReal.toReal_ofReal (show 0 ≤ Point.weight t from (exp_pos _).le)]

lemma base_total {s : ℝ} (hs : 1 < s) : moment K s < ⊤ ∧
    ((moment K s).toReal : ℂ) = (0 : Hecke K).lambda s / 2 ^ slots K := by
  let r (p : Point K) := exp (s * p.b) * p.W.toReal
  have hr (p) : 0 ≤ r p := by unfold r; positivity
  have h := (0 : Hecke K).total hs
  have g : (0 : Hecke K).rain (fun x ↦ wave x s) = fun p ↦ (r p : ℂ) := by
    funext p
    simp [rain, Seed.wave, b, (drip_base p).1, r]
  rw [g] at h
  have hi : Integrable r Point.vol := h.1.re
  have e : ENNReal.ofReal (∫ p, r p ∂Point.vol) = moment K s := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hr),
      moment, lintegral_charge K (by fun_prop)]
    simp only [r, ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_toReal (drip_base _).2, ep]
  rw [← e, ENNReal.toReal_ofReal (integral_nonneg hr), ← integral_complex_ofReal]
  exact ⟨ENNReal.ofReal_lt_top,h.2⟩
