module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Theta

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open Zeta Real MeasureTheory
open scoped ComplexConjugate ENNReal

variable {K : Type} [Field K] [NumberField K]

private lemma sweep_zero_real {f : Point K → ℝ} (mf : Measurable f)
    (h : ∀ p : Point K, HasSum (fun x ↦ f (p.move x)) 0) :
    ∫ p, f p ∂Point.vol = 0 := by
  by_cases hi : Integrable f Point.vol
  swap; · exact integral_undef hi
  have ex (g : Point K → ℝ≥0∞) (mg : Measurable g) :
      ∫⁻ p, g p ∂Point.vol = ∫⁻ p, Point.sweep g p * p.partition ∂Point.vol := by
    rw [← Point.exchange mg Point.meas_partition]
    simp [Point.unity]
  have aux {a : Kˣ → ℝ} (ha : HasSum a 0) :
      ∑' x, ENNReal.ofReal (a x) = ∑' x, ENNReal.ofReal (-a x) := by
    have hp : Summable (fun x ↦ (a x)⁺) :=
      ha.summable.abs.of_nonneg_of_le (fun _ ↦ posPart_nonneg _) fun _ ↦
        max_le (le_abs_self _) (abs_nonneg _)
    have hn : HasSum (fun x ↦ (-a x)⁺) (∑' x, (a x)⁺) := by
      rw [← sub_zero (∑' x, (a x)⁺)]
      exact (hp.hasSum.sub ha).congr_fun fun x ↦ by
        rw [posPart_neg]
        linarith [posPart_sub_negPart (a x)]
    have eq := ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ posPart_nonneg _) hn.summable
    rw [hn.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ posPart_nonneg _) hp] at eq
    simpa [posPart_def] using eq
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    ex _ mf.ennreal_ofReal, ex (fun x ↦ ENNReal.ofReal (-f x)) mf.neg.ennreal_ofReal]
  simp_rw [Point.sweep, fun p ↦ aux (h p), sub_self]

lemma sweep_zero {f : Point K → ℂ} (mf : Measurable f)
    (h : ∀ p : Point K, HasSum (fun x ↦ f (p.move x)) 0) :
    ∫ p, f p ∂Point.vol = 0 := by
  by_cases hi : Integrable f Point.vol
  swap; · exact integral_undef hi
  apply Complex.ext
  · exact (integral_re hi).symm.trans (sweep_zero_real
      (Complex.continuous_re.measurable.comp mf) fun p ↦ Complex.reCLM.hasSum (h p))
  · exact (integral_im hi).symm.trans (sweep_zero_real
      (Complex.continuous_im.measurable.comp mf) fun p ↦ Complex.imCLM.hasSum (h p))

lemma vol_pt :
    Point.vol = Measure.sum (fun J : D K ↦ volume.map (pt J)) := by
  let e : D K ≃ Zeta.FI K := ⟨D.fi,FI.fac,D.fac_fi,D.fi_fac⟩
  ext s hs
  rw [Point.vol, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  exact (e.tsum_eq (fun I ↦ (volume.map (Point.mk I)) s)).symm

lemma pt_pres {f : Point K → Point K} (e : D K ≃ D K) {g : Y K → Y K}
    (hg : MeasurePreserving g) (h : ∀ J t, f (pt J t) = pt (e J) (g t)) :
    MeasurePreserving f Point.vol Point.vol := by
  have m := pt_of_meas (f := f) (fun J ↦ by simp_rw [h]; exact (pt_meas _).comp hg.measurable)
  refine ⟨m, ?_⟩
  ext s hs
  rw [Measure.map_apply m hs, vol_pt, Measure.sum_apply _ (m hs), Measure.sum_apply _ hs]
  symm
  rw [← e.tsum_eq]
  refine tsum_congr fun J ↦ ?_
  rw [Measure.map_apply (pt_meas _) hs, Measure.map_apply (pt_meas _) (m hs),
    ← hg.measure_preimage ((pt_meas _ hs).nullMeasurableSet)]
  congr 1
  ext; simp [h]

lemma pres_int {f : Point K → ℂ} {L : Point K → Point K}
    (m : MeasurePreserving L Point.vol Point.vol) (h : Measurable f) :
    ∫ p, f (L p) ∂Point.vol = ∫ p, f p ∂Point.vol := by
  rw [← integral_map m.measurable.aemeasurable h.aestronglyMeasurable, m.map_eq]

namespace Hecke
variable (H : Hecke K)

lemma turn_pres : MeasurePreserving H.turn Point.vol Point.vol :=
  pt_pres (Equiv.subLeft H.pad) (Measure.measurePreserving_neg _) (H.turn_pt)

lemma drift (I : D K) : ∃ L : Point K → Point K, MeasurePreserving L Point.vol Point.vol ∧
    (∀ p, H.b (L p) = H.b p) ∧ (∀ p, pj (L p) = pj p - I) ∧
    (∀ p x, L (p.move x) = (L p).move x) := by
  let t : Y K := fun _ ↦ log I.norm / Fintype.card (Arch K)
  have ht : sumArch t = log I.norm := by
    rw [sumArch_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity)]
  refine ⟨fun p ↦ pt (pj p - I) (p.y+t), pt_pres (Equiv.subRight I)
    (measurePreserving_add_right volume t) (by simp), ?_, by simp, ?_⟩
  · intro p; induction p using pt_rec
    simp [b_pt, Point.sumArch_add, ht, sub_eq_add_neg, D.ln_add, D.ln_neg]
    ring
  · intro p x; induction p using pt_rec; simp [pt_move, sub_right_comm _ I,
      add_right_comm _ t]

def origin (p : Point K) := H.paint (pj p) 0

lemma cancel (ne : H ≠ 0) {f : Point K → ℂ} (mf : Measurable f)
    (g k : ℝ → ℂ)
    (hs : ∀ p : Point K, HasSum (fun x ↦ f (p.move x))
      (g (H.b p) * H.origin p + k (H.b p) * conj (H.origin (H.turn p)))) :
    ∫ p, f p ∂Point.vol = 0 := by
  by_cases hi : Integrable f Point.vol
  swap; · exact integral_undef hi
  obtain ⟨I,hI,h⟩ : ∃ I, Away H.F.bad I ∧ H.χ I ≠ 0 := by
    by_contra! nh; exact ne (H.eq_zero nh)
  obtain ⟨L,m,b,j,c⟩ := H.drift I
  have he : (∫ p, f (L p) - glow (H.χ I) * f p ∂Point.vol) = 0 := by
    refine sweep_zero ((mf.comp m.measurable).sub (measurable_const.mul mf)) fun p ↦ ?_
    simp_rw [c]
    have g' := (hs (L p)).sub ((hs p).mul_left (glow (H.χ I)))
    simp only [b, origin, turn, pj_pt, j] at g'
    rw [show H.pad - (pj p - I) = H.pad - pj p - (-I) by abel,
      H.paint_shift _ hI, H.paint_shift _ hI.neg, map_neg, glow_neg, map_mul,
      starRingEnd_self_apply, mul_add (glow _), mul_left_comm (glow _) (g _),
      mul_left_comm (glow _) (k _), sub_self] at g'
    exact g'
  rw [integral_sub (show Integrable (fun p ↦ f (L p)) _ from
    m.integrable_comp_of_integrable hi) (hi.const_mul _), pres_int m mf,
    integral_const_mul, ← one_sub_mul] at he
  exact (mul_eq_zero.mp he).resolve_left
    (sub_ne_zero.mpr (Ne.symm (mt glow_eq_one.mp h)))

/-- Single Gaussian term. -/
def drip (p : Point K) := Paint.ink H.F.bad H.χ (-pj p) * Point.weight p.y

lemma drip_meas : Measurable H.drip := pt_of_meas fun J ↦ by
  simp only [drip, pj_pt, pt_y, Point.weight, sumArch]
  fun_prop

lemma drip_move (J : D K) (t : Y K) (x : Kˣ) :
    H.drip ((pt J t).move x) =
      if (x:K) ∈ J.lat then H.paint J x * fleck t x else 0 := by
  simp only [pt_move, drip, pj_pt, pt_y, neg_sub, Paint.ink, sub_nonneg,
    ← lat_iff x.ne_zero, ← H.paint_val]
  split
  · rename_i h
    change _ = H.paint J x * ↑(gau 1 (lat J.fi t ⟨x,h⟩))
    rw [Point.weight, gau, qf_lat]
    simp [archLog, exp_add, exp_log (norm_place_pos _ x)]
  · exact zero_mul _

lemma drip_sum (p : Point K) :
    HasSum (fun x ↦ H.drip (p.move x)) (H.burst p - H.origin p) := by
  induction p using pt_rec
  rename_i J t
  let f (x : K) := if x ∈ J.lat then H.paint J x * fleck t x else 0
  have h : HasSum f (H.theta J t) := by
    rw [← (Subtype.val_injective (p := fun x ↦ x ∈ J.lat)).hasSum_iff
      (fun x hx ↦ ite_eq_right (fun he ↦ hx ⟨⟨x,he⟩,rfl⟩))]
    exact (H.theta_sum J t).congr_fun fun x ↦ ite_eq_left x.property
  have h0 : f 0 = H.paint J 0 := by simp [f,fleck_zero]
  have hs := (Units.val_injective.hasSum_iff (fun x hx ↦ by
    have hx' : x = 0 := by by_contra ne; exact hx ⟨Units.mk0 _ ne,rfl⟩
    simp [hx',h0])).mpr (h.sub (hasSum_ite_eq (0:K) (H.paint J 0)))
  simp only [burst, origin, pj_pt, pt_y]
  exact hs.congr_fun fun x ↦ by simp [drip_move,f]

def rain (g : ℝ → ℂ) (p : Point K) := g (H.b p) * H.drip p

lemma rain_meas {g : ℝ → ℂ} (m : Measurable g) : Measurable (H.rain g) :=
  (m.comp H.b_meas).mul H.drip_meas

lemma rain_sum (g : ℝ → ℂ) (p : Point K) :
    HasSum (fun x ↦ H.rain g (p.move x))
      (g (H.b p) * (H.burst p - H.origin p)) := by
  simp_rw [rain,b_move]
  exact (H.drip_sum p).mul_left _

theorem rain_flip (ne : H ≠ 0) {g k : ℝ → ℂ} (mg : Measurable g) (mk : Measurable k)
    (he : ∀ r, g r = conj (k (-r)) * exp r)
    (ig : Integrable (H.rain g) Point.vol)
    (ik : Integrable (H.rain k) Point.vol) :
    (∫ p, H.rain g p ∂Point.vol) = H.root * conj (∫ p, H.rain k p ∂Point.vol) := by
  rw [← pres_int H.turn_pres (H.rain_meas mk), ← integral_conj, ← integral_const_mul,
    ← sub_eq_zero, ← integral_sub ig
      (show Integrable (fun a ↦ H.root * conj (H.rain k (H.turn a))) Point.vol from
        (Complex.conjCLE.toContinuousLinearMap.integrable_comp (H.turn_pres.integrable_comp_of_integrable ik)).const_mul H.root)]
  refine H.cancel ne ((H.rain_meas mg).sub (measurable_const.mul
    (Complex.continuous_conj.measurable.comp ((H.rain_meas mk).comp H.turn_meas)))) (fun r ↦ -g r)
    (fun r ↦ H.root * conj (k (-r))) (fun p ↦ ?_)
  simp_rw [turn_move]
  have eq : g (H.b p) * (H.burst p - H.origin p) -
      H.root * conj (k (H.b (H.turn p)) * (H.burst (H.turn p) - H.origin (H.turn p))) =
      -g (H.b p) * H.origin p +
        H.root * conj (k (-H.b p)) * conj (H.origin (H.turn p)) := by
    rw [he, b_turn, map_mul, map_sub]
    linear_combination conj (k (-H.b p)) * H.burst_turn p
  rw [← eq]
  exact (H.rain_sum g p).sub
    (((Equiv.inv Kˣ).hasSum_iff.mpr (H.rain_sum k (H.turn p))).star.mul_left _)

/-- Norm one from Poisson twice, provided there's a nonzero integral. -/
lemma rain_unit {g : ℝ → ℂ} (m : Measurable g)
    (h : (∫ p, H.rain g p ∂Point.vol) ≠ 0) : ‖H.root‖ = 1 := by
  by_cases ne : H = 0
  · simp [ne]
  obtain ⟨p,hp⟩ : ∃ p, H.burst p ≠ 0 := by
    by_contra! hn
    exact h (H.cancel ne (H.rain_meas m) (fun r ↦ -g r) (fun _ ↦ 0)
      (fun p ↦ by simpa [hn] using H.rain_sum g p))
  have ha := congrArg norm (H.burst_turn p)
  have hb := congrArg norm (H.burst_turn (H.turn p))
  simp only [turn_turn, b_turn, norm_mul, Complex.norm_of_nonneg (exp_pos _).le,
    Complex.norm_conj] at ha hb
  rw [exp_neg] at hb
  cash [exp_pos (H.b p), norm_pos_iff.mpr hp, norm_nonneg H.root]
