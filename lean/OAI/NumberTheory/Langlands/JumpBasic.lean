module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JumpDefs
public import OAI.NumberTheory.Langlands.DistributionDefs
public import OAI.Analysis.Langlands.Corr
import OAI.Analysis.Langlands.CorrConv
import OAI.LieTheory.Langlands.Conv
import OAI.NumberTheory.Langlands.Distribution
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.TimeGroup.Test

/-!
# Correlations and jump increments
-/

public section

open Set MeasureTheory
open scoped Pointwise

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open TimeGroup

variable {G : Type*}

namespace ArithmeticIntersections

lemma window_mono (G : Type*) : Monotone (window G) :=
  fun _ _ h _ hx => le_trans hx h

lemma compact_window (G : Type*) [TopologicalSpace G] [CompactSpace G] (T : ℝ) :
    IsCompact (window G T) :=
  have e : window G T = (fun z => z.1.toAdd) ⁻¹' Icc (-T) T := by ext x; simp [window, abs_le]
  e ▸ isProperMap_time.isCompact_preimage isCompact_Icc

lemma exists_window [TopologicalSpace G] {K : Set (TimeGroup G)} (hK : IsCompact K) :
    ∃ T : ℝ, 0 < T ∧ K ⊆ window G T := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (f := fun x => x.1.toAdd) continuous_fst.continuousOn
  exact ⟨max M 1, by positivity, fun x hx => (hM x hx).trans (le_max_left ..)⟩

lemma spanLE_of_support {F : TimeGroup G → ℝ} {T : ℝ}
    (h : Function.support F ⊆ window G T) : SpanLE F (T+T) :=
  fun _ hx _ hy => (abs_sub ..).trans (add_le_add (h hx) (h hy))

lemma window_inv [Group G] (T : ℝ) : (window G T)⁻¹ = window G T := by
  ext x
  change |-x.1.toAdd| ≤ T ↔ |x.1.toAdd| ≤ T
  rw [abs_neg]

lemma window_mul [Group G] (S T : ℝ) : window G S * window G T ⊆ window G (S+T) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (abs_add_le x.1.toAdd y.1.toAdd).trans (add_le_add hx hy)

end ArithmeticIntersections

variable [Group G] [TopologicalSpace G] [MeasurableSpace G]

lemma IsGroupTest.isSignal [IsMatrixLie G] [OpensMeasurableSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : G → E} (h : IsGroupTest F) : IsSignal F :=
  .of_continuous h.continuous h.hasCompactSupport

namespace ArithmeticIntersections

variable [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  {F H : TimeGroup G → ℝ}

lemma corr_eq_mulCorr (F H : TimeGroup G → ℝ) : corr F H = mulCorr (kappa G) F H := rfl

lemma corr_inv (F H : TimeGroup G → ℝ) (z : TimeGroup G) :
    corr F H z⁻¹ = corr H F z :=
  mulCorr_inv (kappa G) F H z

lemma corr_support : Function.support (corr F H) ⊆
    (Function.support F)⁻¹ * Function.support H :=
  support_mulCorr_subset (kappa G) F H

lemma SpanLE.corr_support {T : ℝ} (h : SpanLE F T) :
    Function.support (corr F F) ⊆ window G T := by
  refine _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.corr_support.trans ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have ht := h y hy x⁻¹ hx
  change |y.1.toAdd - -x.1.toAdd| ≤ T at ht
  rw [sub_neg_eq_add, add_comm] at ht
  exact ht

lemma corr_one (F : TimeGroup G → ℝ) :
    corr F F 1 = ∫ x, F x ^ 2 ∂kappa G := by simp [corr, sq]

lemma corr_one_nonneg (F : TimeGroup G → ℝ) : 0 ≤ corr F F 1 := by
  rw [corr_one]
  exact integral_nonneg fun _ => sq_nonneg _

lemma jump_nonneg (F : TimeGroup G → ℝ) (z : TimeGroup G) : 0 ≤ jump F z :=
  integral_nonneg fun _ => sq_nonneg _

lemma integrable_corr (hf : IsSignal F) (hh : IsSignal H) (z : TimeGroup G) :
    Integrable (fun x => F x * H (x*z)) (kappa G) :=
  integrable_mulCorr _ hf hh z

lemma jump_eq (hf : IsSignal F) (z : TimeGroup G) :
    jump F z = 2 * (corr F F 1 - corr F F z) := by
  have hi : Integrable (fun x => F x ^ 2) (kappa G) := by simp_rw [sq]; exact (hf.mul hf).integrable
  have he x : (F (x*z) - F x)^2 = F (x*z)^2 + F x ^ 2 - 2 * (F x * F (x*z)) := by ring
  unfold jump
  simp_rw [he]
  have hai : Integrable (fun x => F (x*z) ^ 2 + F x ^ 2) (kappa G) := (hi.comp_mul_right z).add hi
  rw [integral_sub hai ((integrable_corr hf hf z).const_mul 2),
    integral_add (hi.comp_mul_right z) hi, integral_const_mul,
    integral_mul_right_eq_self (fun x => F x ^ 2), ← corr_one]
  change _ + _ - 2 * corr F F z = _
  ring

lemma corr_le (hf : IsSignal F) (z : TimeGroup G) : corr F F z ≤ corr F F 1 := by
  linarith [jump_nonneg F z, jump_eq hf z]

lemma corr_lower (hf : IsSignal F) (hh : IsSignal H) (z : TimeGroup G) :
    -(corr F F 1 + corr H H 1) ≤ 2 * corr F H z := by
  have hi {f : TimeGroup G → ℝ} (h : IsSignal f) :
      Integrable (fun x => f x ^ 2) (kappa G) := by simp_rw [sq]; exact (h.mul h).integrable
  rw [corr_one, corr_one, corr,
    ← integral_mul_right_eq_self (fun x => H x ^ 2) z, ← integral_add (hi hf) ((hi hh).comp_mul_right z),
    ← integral_neg, ← integral_const_mul]
  exact integral_mono (((hi hf).add ((hi hh).comp_mul_right z)).neg)
    ((integrable_corr hf hh z).const_mul _) fun x => by
      change -(F x ^ 2 + H (x*z)^2) ≤ _
      linarith [sq_nonneg (F x + H (x*z))]

lemma abs_corr_le (hf : IsSignal F) (z : TimeGroup G) : |corr F F z| ≤ corr F F 1 :=
  abs_le.mpr ⟨by linarith [corr_lower hf hf z], corr_le hf z⟩

lemma jump_le (hf : IsSignal F) (z : TimeGroup G) : jump F z ≤ 4 * corr F F 1 := by
  rw [jump_eq hf]
  linarith [corr_lower hf hf z]

variable [SecondCountableTopology G]

lemma isSignal_corr (hf : IsSignal F) (hh : IsSignal H) : IsSignal (corr F H) :=
  hf.mulCorr hh

variable [T2Space G]

lemma continuous_corr (hf : IsSignal F) (hh : IsSignal H) : Continuous (corr F H) :=
  hf.continuous_mulCorr hh

lemma continuous_jump (hf : IsSignal F) : Continuous (jump F) := by
  rw [show jump F = _ from funext (jump_eq hf)]
  exact continuous_const.mul (continuous_const.sub (continuous_corr hf hf))

end ArithmeticIntersections

open ArithmeticIntersections

lemma IsGroupTest.corr [IsMatrixLie G] [CompactSpace G] [BorelSpace G]
    {F H : TimeGroup G → ℝ} (hf : IsGroupTest F) (hh : IsGroupTest H) :
    IsGroupTest (corr F H) := by
  refine ⟨?_, (isSignal_corr hf.isSignal hh.isSignal).hasCompactSupport⟩
  rw [corr_eq_mulCorr, mulCorr_eq_mulConv]
  exact hh.smooth.mulConv_right hh.hasCompactSupport
    hf.comp_inv.isSignal.integrable.locallyIntegrable

namespace ArithmeticIntersections

variable [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] {F H : TimeGroup G → ℝ}

lemma integrable_jump (hf : IsSignal F) (z : TimeGroup G) :
    Integrable (fun x => (F (x*z) - F x)^2) (kappa G) := by
  simp_rw [sq]
  have h := (hf.comp_homeomorph (.mulRight z)).sub hf
  exact (h.mul h).integrable

lemma corr_add (hf : IsSignal F) (hh : IsSignal H) :
    corr (F+H) (F+H) = corr F F + corr F H + (corr H F + corr H H) := by
  simp only [corr_eq_mulCorr]
  rw [mulCorr_add_left _ hf hh (hf.add hh), mulCorr_add_right _ hf hf hh,
    mulCorr_add_right _ hh hf hh]

lemma corr_disjoint (hd : ∀ᵐ x ∂kappa G, F x * H x = 0) :
    corr F H 1 = 0 :=
  integral_eq_zero_of_ae (by simpa)

lemma corr_add_one (hf : IsSignal F) (hh : IsSignal H)
    (hd : ∀ᵐ x ∂kappa G, F x * H x = 0) :
    corr (F+H) (F+H) 1 = corr F F 1 + corr H H 1 := by
  rw [corr_add hf hh]
  have he : corr H F 1 = 0 := by rw [← corr_inv, inv_one, corr_disjoint hd]
  simp [he, corr_disjoint hd]

lemma jump_disjoint (hf : IsSignal F) (hh : IsSignal H)
    (hd : ∀ᵐ x ∂kappa G, F x * H x = 0) :
    jump (F+H) = jump F + jump H - (2 : ℝ) • (corr F H + corr H F) := by
  ext
  rw [jump_eq (hf.add hh), corr_add_one hf hh hd, corr_add hf hh]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    jump_eq hf, jump_eq hh]
  ring

lemma corr_le_jump_disjoint (hf : IsSignal F) (hh : IsSignal H)
    (hd : ∀ᵐ x ∂kappa G, F x * H x = 0) (z : TimeGroup G) :
    ‖corr F H z‖ ≤ jump F z + jump H z := by
  unfold jump corr
  rw [← integral_add (integrable_jump hf z) (integrable_jump hh z)]
  apply norm_integral_le_of_norm_le ((integrable_jump hf z).add (integrable_jump hh z))
  filter_upwards [hd, (measurePreserving_mul_right (kappa G) z).quasiMeasurePreserving.ae hd]
    with x hx hy
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rcases mul_eq_zero.mp hx with h|h
  · rw [h, zero_mul, abs_zero]; positivity
  rcases mul_eq_zero.mp hy with k|k
  · rw [h, k, zero_sub, sub_zero, neg_sq, abs_le]
    constructor <;> nlinarith [sq_nonneg (F x + H (x*z)), sq_nonneg (F x - H (x*z))]
  · rw [k, mul_zero, abs_zero]; positivity

lemma corr_support_window {T : ℝ} (hf : Function.support F ⊆ window G T)
    (hh : Function.support H ⊆ window G T) :
    Function.support (corr F H) ⊆ window G (T+T) := by
  refine corr_support.trans ((mul_subset_mul ?_ hh).trans (window_mul T T))
  exact (inv_subset_inv.mpr hf).trans_eq (window_inv T)

lemma integral_corr_swap (F H : TimeGroup G → ℝ) (Ω : Measure (TimeGroup G))
    [Ω.IsInvInvariant] :
    ∫ z, corr F H z ∂Ω = ∫ z, corr H F z ∂Ω := by
  rw [← integral_inv_eq_self]
  simp_rw [corr_inv]

variable [SecondCountableTopology G]
open scoped ENNReal

lemma HasJumpFormula.disjoint {Ω : Measure (TimeGroup G)} [Ω.IsInvInvariant]
    {E : (TimeGroup G → ℝ) → ℝ≥0∞} (hj : HasJumpFormula E Ω)
    (hf : IsSignal F) (hh : IsSignal H) (ef : E F ≠ ∞) (eh : E H ≠ ∞)
    (hd : ∀ᵐ x ∂kappa G, F x * H x = 0) : DisjointCost E Ω F H := by
  obtain ⟨T, hT, hs⟩ := exists_window (hf.hasCompactSupport.union hh.hasCompactSupport)
  have sf : Function.support F ⊆ window G T :=
    (subset_tsupport F).trans (subset_union_left.trans hs)
  have sh : Function.support H ⊆ window G T :=
    (subset_tsupport H).trans (subset_union_right.trans hs)
  have sa : Function.support (F+H) ⊆ window G T :=
    (Function.support_add ..).trans (union_subset sf sh)
  let U := window G (T+T)
  have hp := add_pos hT hT
  have jf : Integrable (jump F) (Ω.restrict U) := (hj.finite_iff hp hf).mp ef
  have jh : Integrable (jump H) (Ω.restrict U) := (hj.finite_iff hp hh).mp eh
  have cf : Integrable (corr F H) (Ω.restrict U) :=
    (jf.add jh).mono' (isSignal_corr hf hh).measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (corr_le_jump_disjoint hf hh hd))
  have hd' : ∀ᵐ x ∂kappa G, H x * F x = 0 := by simpa only [mul_comm] using hd
  have ch : Integrable (corr H F) (Ω.restrict U) :=
    (jh.add jf).mono' (isSignal_corr hh hf).measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall (corr_le_jump_disjoint hh hf hd'))
  have ci := (cf.add ch).smul (2 : ℝ)
  have ea : E (F+H) ≠ ∞ := by
    apply (hj.finite_iff hp (hf.add hh)).mpr
    rw [jump_disjoint hf hh hd]
    exact (jf.add jh).sub ci
  refine ⟨ea, (integrableOn_iff_integrable_of_support_subset
    (corr_support_window sf sh)).mp cf, ?_⟩
  have ii {f : TimeGroup G → ℝ} (hf : Function.support f ⊆ U) :
      ∫ z in U, f z ∂Ω = ∫ z, f z ∂Ω :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
      not_not.mp (mt (@hf z) hz))
  rw [hj.eq hp hf (spanLE_of_support sf) ef, hj.eq hp hh (spanLE_of_support sh) eh,
    hj.eq hp (hf.add hh) (spanLE_of_support sa) ea,
    ← corr_one, ← corr_one, ← corr_one, corr_add_one hf hh hd,
    jump_disjoint hf hh hd, integral_sub' (jf.add jh) ci, integral_add' jf jh]
  simp only [Pi.smul_apply]
  rw [integral_smul,
    integral_add' cf ch, ii (corr_support_window sf sh), ii (corr_support_window sh sf),
    integral_corr_swap H F]
  simp only [smul_eq_mul]
  ring

end ArithmeticIntersections

end OAI.NumberTheory.Langlands
