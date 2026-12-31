module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.ArtinBound
public import OAI.NumberTheory.Langlands.HeckeChar.Euler
public import OAI.NumberTheory.Langlands.EulerData.Trace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Basic
import OAI.NumberTheory.Langlands.CylExtend
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch

/-!
# Wave mass outside a field subgroup, proof
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Wave

open _root_.MeasureTheory TimeGroup _root_.NumberField NumberField
open scoped ContDiff ComplexConjugate ComplexOrder


private theorem zeta_lower (F : Type) [Field F] [NumberField F]
    (h : ℝ → ℂ) (hh : ∀ x, conj (h (-x)) = h x) (hp : ∀ x, 0 ≤ h x) (h1 : h 0 = 1) :
    -(PNT.logRD F + 2 * max ‖archDist 0 h‖ ‖archDist 1 h‖) * Module.finrank ℚ F ≤
      ((1 : HeckeChar F).euler.trace h).re := by
  rw [EulerData.trace, funext hh, Complex.add_re, Complex.conj_re,
    EulerData.half, Complex.add_re, Complex.sub_re, h1, mul_one,
    HeckeChar.euler_conductor, HeckeChar.conductorNorm_one, Nat.cast_one, mul_one,
    Complex.div_ofNat_re, Complex.ofReal_re, neg_mul, add_mul, PNT.logRD,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  let D := (1 : HeckeChar F).euler
  have p : 0 ≤ ∑' m, D.primeTerm h m := by
    apply tsum_nonneg
    intro m
    apply mul_nonneg _ (hp _)
    have hw : 0 ≤ primeWeightK m := mul_nonneg m.1.logNorm_pos.le (Real.exp_pos _).le
    apply mul_nonneg (by exact_mod_cast hw)
    simp [EulerData.coeff, D, HeckeChar.euler_roots, LocalChar.roots]
  have a : ‖(D.shifts.map (fun μ => archDist μ h)).sum‖ ≤
      (Module.finrank ℚ F : ℝ) * max ‖archDist 0 h‖ ‖archDist 1 h‖ := by
    have card : D.shifts.card = Module.finrank ℚ F := by
      simp [D, EulerData.shifts, Multiset.card_sum, HeckeChar.euler_arch, LocalChar.card_shifts,
        InfinitePlace.absDegree_comp, InfinitePlace.sum_mult_eq]
    rw [← card, ← nsmul_eq_mul]
    apply (norm_multiset_sum_le _).trans
    rw [Multiset.map_map]
    rw [← Multiset.card_map (((‖·‖) ∘ fun μ => archDist μ h)) D.shifts]
    apply Multiset.sum_le_card_nsmul
    intro x hx
    obtain ⟨μ, hμ, rfl⟩ := Multiset.mem_map.mp hx
    obtain rfl|rfl : μ = 0 ∨ μ = 1 := by
      simp [D, EulerData.shifts, HeckeChar.euler_arch] at hμ
      obtain ⟨v, hμ⟩ := hμ
      simp [LocalChar.shifts, LocalChar.shift] at hμ
      split at hμ <;> simp at hμ <;> tauto
    · exact le_max_left _ _
    · exact le_max_right _ _
  have := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans a)
  have : 0 ≤ (∑' m, D.primeTerm h m).re := p.1
  linarith

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [MeasurableSpace K] [BorelSpace K] [Wave K]

private lemma slab_le (B : Basic (L K) (omega K)) (U : OpenSubgroup K)
    (T : ℝ) (h : ℝ → ℂ) (hc : ContDiff ℝ ∞ h) (hk : HasCompactSupport h)
    (hs : ∀ x, h (-x) = h x) (hp : ∀ x, 0 ≤ h x) (h1 : ∀ x, |x| ≤ T → h x = 1) :
    omega K {z | |z.1.toAdd| ≤ T ∧ z.2 ∉ U} ≤
      ENNReal.ofReal ((L K (fun z => h z.1.toAdd)).re -
        (L K (extend U (fun z => h z.1.toAdd))).re) := by
  let g := extend U (fun z => h z.1.toAdd)
  let f := (fun z : TimeGroup K => h z.1.toAdd) - g
  have out z (hz : z.2 ∉ U) : f z = h z.1.toAdd := by
    simp [f, g, extend_eq_zero U _ hz]
  have inside z (hz : z.2 ∈ U) : f z = 0 := by
    obtain ⟨y, rfl⟩ := (mem_range_incl U z).mpr hz
    simp [f, g]
  have pos : ∀ z, 0 ≤ (f z).re := by
    intro z
    by_cases hz : z.2 ∈ U
    · simp [inside z hz]
    rw [out z hz]; exact (hp _).1
  have symd z : f z⁻¹ = f z := by
    by_cases hz : z.2 ∈ U
    · rw [inside z hz, inside _ (U.inv_mem hz)]
    rw [out z hz, out _ (mt U.inv_mem_iff.mp hz)]
    exact hs _
  have hg : CylTest g := (cylTest_of_time hc hk).extend
  have hf : CylTest f := (cylTest_of_time hc hk).sub hg
  have int := B.integrable hf symd (inside 1 U.one_mem)
  have supp : 1 ∉ tsupport f := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [continuous_snd.continuousAt (U.isOpen.mem_nhds U.one_mem)] with z hz
    exact inside z hz
  have hav := B.add hf hg
  rw [show f + g = _ from sub_add_cancel _ _, B.eq_integral hf supp] at hav
  rw [hav, Complex.add_re, add_sub_cancel_right, ← RCLike.re_to_complex, ← integral_re int,
    ofReal_integral_eq_lintegral_ofReal int.re (Filter.Eventually.of_forall pos)]
  have hm : MeasurableSet {z : TimeGroup K | |z.1.toAdd| ≤ T ∧ z.2 ∉ U} :=
    (show MeasurableSet {z : TimeGroup K | |z.1.toAdd| ≤ T} from
      measurableSet_le (by fun_prop) measurable_const).inter
      (measurable_snd (U.isOpen.measurableSet.compl))
  rw [← lintegral_indicator_one hm]
  apply lintegral_mono
  apply Set.indicator_le
  rintro z ⟨hz, hz'⟩
  simp [out z hz', h1 _ hz]

theorem artinBound_of_trace (B : Basic (L K) (omega K))
    (ht : ∀ {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      (h : ℝ → ℂ), ContDiff ℝ ∞ h → HasCompactSupport h →
      Lsub (KF K ι) (fun z => h z.1.toAdd) = (1 : HeckeChar F).euler.trace h) :
    ArtinBound K := by
  constructor
  intro T
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := max 1 T
      rOut := max 1 T + 1
      rIn_pos := by positivity
      rIn_lt_rOut := lt_add_one _ }
  let h (x : ℝ) : ℂ := b x
  have hc : ContDiff ℝ ∞ h := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hk : HasCompactSupport h := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hs x : h (-x) = h x := congrArg Complex.ofReal (b.neg x)
  have hp x : 0 ≤ h x := by unfold h; exact_mod_cast b.nonneg' x
  have h1 x (hx : |x| ≤ T) : h x = 1 := by
    unfold h; rw [b.one_of_mem_closedBall, Complex.ofReal_one]
    rw [Metric.mem_closedBall, Real.dist_0_eq_abs]
    exact hx.trans (le_max_right _ _)
  let A := 2 * max ‖archDist 0 h‖ ‖archDist 1 h‖
  let W := L K (fun z => h z.1.toAdd)
  refine ⟨‖W‖ + A, by unfold A; positivity, ?_⟩
  intro F _ _ ι
  apply (slab_le K B _ T h hc hk hs hp h1).trans
  apply ENNReal.ofReal_le_ofReal
  have z := zeta_lower F h (by intro x; rw [hs]; simp [h]) hp (by
    simp [h, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)])
  rw [← ht ι h hc hk, Lsub, KF.index, mul_comm (_ : ℂ),
    Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at z
  have := le_of_mul_le_mul_right z (Nat.cast_pos.mpr Module.finrank_pos)
  linarith [Complex.re_le_norm W]
