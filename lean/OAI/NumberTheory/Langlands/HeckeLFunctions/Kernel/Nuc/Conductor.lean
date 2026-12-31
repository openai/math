module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Weight
public import OAI.NumberTheory.Langlands.FundamentalCurve.CharacterLaw.Character
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Spectra
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Witness
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Energy.Done
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.MotionRational
import OAI.NumberTheory.Langlands.Cyl
import OAI.NumberTheory.Langlands.CountProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Reg.Absolute
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.EulerData.CountBounds
import OAI.NumberTheory.Langlands.FiniteOffOne

/-!
# Conductor comparison of the weight

First compare against conductor at an offset, using trace estimates
both for the wave and for Euler data. Obtain also the variation
estimates of Paper 3 §28, and hence moderation needed in the sampling theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve
open scoped NNReal ENNReal

open scoped ComplexConjugate ContDiff
open Energy

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

def packet (ρ : UDual K) (t : ℝ) : URep.Class (ZF K (.id ℚ)) :=
  ((mode ρ t).urep.cl.comp (ZF.subtype K (.id ℚ))).dual

theorem packet_dim (ρ : UDual K) (t : ℝ) : (packet ρ t).dim = ρ.dim := by
  rw [packet, URep.Class.dim_dual, URep.Class.dim_comp, URep.dim_cl]; rfl

private theorem packet_char (ρ : UDual K) (t : ℝ) (z : ZF K (.id ℚ)) :
    (packet ρ t).dual.char z = (ρ.dim : ℂ) * char ρ t (ZF.subtype K _ z) := by
  rw [packet, URep.Class.dual_dual, URep.Class.char_comp, URep.char_cl, char,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr ρ.dim_pos.ne')]

variable [MeasurableSpace K] [Wave K]

variable [Stabilizers K] [FullLocal K]

def objective (ρ : UDual K) (t : ℝ) : ℝ :=
  (packet ρ t).euler.countWeight 0 / ρ.dim

structure ConductorClaim (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [Wave K] [Stabilizers K] [FullLocal K] : Prop where
  error : ∃ C, ∀ (ρ : UDual K) t, |(weight ρ t : ℝ) - objective ρ t| ≤ C
  compare : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ (ρ : UDual K) t,
    (weight ρ t : ℝ) ≤ c * objective ρ t ∧ objective ρ t ≤ d * weight ρ t
  variation : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : UDual K) t u,
    let l := Real.log (2 + 2 * Real.pi * |t - u|)
    (weight ρ t : ℝ) - weight ρ u ≤ C * l ∧
      l ≤ C * ((weight ρ t : ℝ) + weight ρ u)

private theorem formula [CharacterLaw K] [Wave.Laws K]
    {h : ℝ → ℂ} (hc : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) (ρ : UDual K) (t) :
    (packet ρ t).euler.trace h =
      ρ.dim * Wave.L K (fun z => h (x z) * char ρ t z) := by
  have ki : (KF K (.id ℚ)).index = 1 :=
    Subgroup.index_eq_one.mpr (top_unique (fun k _ => KF.rational_mem K _ k))
  rw [← CharacterLaw.formula _ _ hc hs, Wave.Lsub, ki, Nat.cast_one, one_mul,
    ← smul_eq_mul]
  refine Eq.trans ?_ (Wave.Laws.basic.smul _ ((cylTest_of_time hc hs).mul_right (good ρ t).smooth))
  congr 1
  funext z
  obtain ⟨y,rfl⟩ := ZF.subtype_surjective K (.id ℚ) z
  change TimeGroup.extend _ _ (incl _ y) = _
  rw [extend_incl, packet_char]
  exact mul_left_comm _ _ _

variable [EulerBounds K]

omit [MeasurableSpace K] [Wave K] in
private theorem card (ρ : UDual K) (t) : (packet ρ t).euler.shifts.card = ρ.dim := by
  rw [EulerBounds.shifts_card, packet_dim, Module.finrank_self, one_mul]

omit [MeasurableSpace K] [Wave K] in
private theorem lower (ρ : UDual K) (t) : Real.log 2 ≤ objective ρ t := by
  have n : (0 : ℝ) < ρ.dim := Nat.cast_pos.mpr ρ.dim_pos
  rw [objective, le_div_iff₀ n, mul_comm, ← card ρ t]
  exact EulerData.card_le_countWeight
    (EulerBounds.countParams (packet ρ t)).conductor_ge_one _

open Reg EulerData in
private theorem probe :
  ∃ (h : ℝ → ℂ), ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ h 0 = 1 ∧
    ∃ C : ℝ, ∀ d : EulerData ℚ, d.CountParams 0 →
      ∀ T, ‖d.trace (modulate h T) + d.countWeight T‖ ≤ C * d.shifts.card := by
  have hs (x : ℝ) (hx : x ∈ Function.support bump) : |x| < Real.log 2 :=
    (lt_of_not_ge <| fun h => hx (bump_vanish h)).trans (by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹) (by norm_num)
      rw [Real.log_inv] at h; linarith)
  obtain ⟨C,_,h⟩ := modulate_error bump_smooth bump_hasCompactSupport hs
  refine ⟨bump,bump_smooth,bump_hasCompactSupport,bump_zero,C,fun d hd T => ?_⟩
  have h := h hd T
  rw [show poleTerms 0 _ = 0 by simp [poleTerms],
    zero_sub, bump_zero, mul_one, ← neg_add', norm_neg] at h
  exact h

variable [CharacterLaw K] [Wave.Laws K]

open EulerData in
private theorem err (e : Energy.Estimates K) :
    ∃ C, ∀ (ρ : UDual K) t u, |(weight ρ t : ℝ) -
      (packet ρ u).euler.countWeight (warp (t-u)) / ρ.dim| ≤ C := by
  obtain ⟨h,hc,hs,h0,C,ch⟩ := probe
  obtain ⟨B,bh⟩ := e.response hc hs
  refine ⟨B+C, fun ρ t u => ?_⟩
  have b := bh _ (good ρ t)
  rw [h0, mul_one] at b
  change ‖Wave.L K _ + weight ρ t‖ ≤ B at b
  have n : (0 : ℝ) < ρ.dim := Nat.cast_pos.mpr ρ.dim_pos
  have n' : (ρ.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ρ.dim_pos.ne'
  have par := EulerBounds.countParams (packet ρ u)
  have c := ch (packet ρ u).euler ⟨par.conductor_ge_one, par.shifts_nonneg, by simp⟩ (warp (t-u))
  have key : (fun z => modulate h (warp (t-u)) (x z) * char ρ u z) =
      (fun z => h (x z) * char ρ t z) := by
    funext z
    rw [char_shift ρ t u, modulate, warp_apply, Energy.cis, Real.fourierChar_apply]
    push_cast
    ring_nf
  rw [formula (modulate_contDiff hc _) (modulate_compact hs _), key, card] at c
  generalize Wave.L K _ = z at b c
  have d : ‖z + ((packet ρ u).euler.countWeight (warp (t-u)) / ρ.dim : ℝ)‖ ≤ C := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, ← mul_div_cancel_right₀ z n',
      ← add_div, mul_comm z, norm_div, Complex.norm_natCast]
    exact (div_le_iff₀ n).mpr c
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← add_sub_add_left_eq_sub _ _ z]
  exact (norm_sub_le ..).trans (add_le_add b d)

private theorem compare_of {a b m c : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (h : a - b ≤ c) (hb : m ≤ b) : a ≤ (1 + c / m) * b := by
  have k := mul_le_mul_of_nonneg_left hb (show 0 ≤ c / m by positivity)
  rw [div_mul_cancel₀ _ hm.ne'] at k
  linarith

private theorem log_bounds (D : EulerData ℚ) (hc : 1 ≤ D.conductor) {r : ℝ} (hr : 0 < r)
    (he : (D.shifts.card : ℝ) = r) (T : ℝ) :
    let l := Real.log (2 + |T|)
    D.countWeight T / r ≤ D.countWeight 0 / r + l ∧
      l ≤ D.countWeight T / r + D.countWeight 0 / r := by
  intro l
  constructor
  · have h : Real.log (1 + |T - 0|) ≤ l :=
      Real.log_le_log (by positivity) (by rw [sub_zero]; linarith)
    rw [div_le_iff₀ hr, add_mul, div_mul_cancel₀ _ hr.ne', mul_comm l, ← he]
    exact (D.countWeight_variation T 0).trans (by gcongr)
  rw [← add_div, le_div_iff₀ hr, mul_comm, ← he, EulerData.countWeight,
    EulerData.countWeight, add_add_add_comm]
  refine le_add_of_nonneg_of_le (add_nonneg (Real.log_nonneg hc) (Real.log_nonneg hc)) ?_
  have h (m : ℂ) : l ≤ Real.log (2 + ‖m + Complex.I * T‖) + Real.log (2 + ‖m‖) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have a := norm_sub_le (m + Complex.I * T) m
    rw [add_sub_cancel_left, norm_mul] at a
    simp at a
    nlinarith [norm_nonneg (m + Complex.I * T), norm_nonneg m]
  simpa [Multiset.sum_map_add] using Multiset.sum_map_le_sum_map
    (s := D.shifts) (fun _ => l) _ (fun m _ => h m)

theorem conductor (e : Energy.Estimates K) : ConductorClaim K := by
  obtain ⟨C,h⟩ := err e
  have diag (ρ : UDual K) t : |(weight ρ t : ℝ) - objective ρ t| ≤ C := by
    simpa [objective, warp_apply] using h ρ t t
  have k : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ge (ρ : UDual K) t : (1 : ℝ) ≤ weight ρ t :=
    (good ρ t).one_le
  refine ⟨⟨C,diag⟩, ?_, ?_⟩
  · refine ⟨1 + |C| / Real.log 2, 1 + |C| / 1, by positivity, by positivity, fun ρ t => ?_⟩
    have h' := (diag ρ t).trans (le_abs_self C)
    exact ⟨compare_of (abs_nonneg _) k (le_of_abs_le h') (lower ρ t),
      compare_of (abs_nonneg _) one_pos
        (le_of_abs_le (by rwa [abs_sub_comm])) (ge ρ t)⟩
  refine ⟨1 + 2 * |C| / Real.log 2, by positivity, fun ρ t u => ?_⟩
  have n : (0 : ℝ) < ρ.dim := Nat.cast_pos.mpr ρ.dim_pos
  have f := log_bounds (packet ρ u).euler (EulerBounds.countParams _).conductor_ge_one n
    (by rw [card]) (warp (t-u))
  have a := abs_le.mp (h ρ t u)
  have b := abs_le.mp (diag ρ u)
  unfold objective at b
  rw [show |warp (t-u)| = 2 * Real.pi * |t-u| by
    rw [warp_apply, abs_mul, abs_neg, abs_of_pos (by positivity)]] at f
  constructor
  · apply compare_of (by positivity) k
    · linarith [f.1, le_abs_self C]
    · exact Real.log_le_log (by norm_num) (le_add_of_nonneg_right (by positivity))
  · apply compare_of (by positivity) k
    · linarith [f.2, le_abs_self C]
    · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2), ge ρ t, ge ρ u]

open scoped Real

set_option backward.isDefEq.respectTransparency.types false in
omit [EulerBounds K] [CharacterLaw K] in
theorem ConductorClaim.moderate [BorelSpace K] [SecondCountableTopology K] (h : ConductorClaim K) :
    Sampling.Moderate (weight (K := K)) := by
  obtain ⟨C,hC,v⟩ := h.variation
  have ge (ρ : UDual K) t : 1 ≤ weight ρ t := (good ρ t).one_le
  have hp : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
  refine ⟨fun ρ => ?_, ge, ?_, fun M => ?_⟩
  · have := Wave.Laws.basic (K := K) |>.finite.sigmaFinite
    have hc : Continuous (fun p : ℝ × TimeGroup K => char ρ p.1 p.2) := by
      rw [show (fun p : ℝ × TimeGroup K => char ρ p.1 p.2) = _
        from funext (fun p => char_shift ρ p.1 0 p.2)]
      have := (good ρ 0).smooth.continuous
      unfold Energy.x
      fun_prop
    unfold weight wt
    apply Measurable.real_toNNReal
    apply measurable_const.add
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right
    apply Continuous.stronglyMeasurable
    exact Complex.continuous_re.comp (continuous_const.sub hc)
  · refine ⟨⟨1+C*(2*π), by positivity⟩, fun ρ t u => ?_⟩
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.norm_eq_abs]
    have h1 : Real.log (2 + 2 * π * |t-u|) ≤ 2 * π * (1+|t-u|) := by
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      linarith
    change _ ≤ (1 + C * (2 * π)) * _ * (weight ρ u : ℝ)
    rw [add_mul, add_mul, one_mul, mul_assoc C]
    refine (sub_le_iff_le_add'.mp (v ρ t u).1).trans (add_le_add ?_ ?_)
    · exact le_mul_of_one_le_left (by positivity) (by simp)
    · exact (mul_le_mul_of_nonneg_left h1 hC).trans
        (le_mul_of_one_le_right (by positivity) (ge ρ u))
  · refine ⟨Real.exp (C * (M + M : ℝ)), fun ρ t u ht hu => ?_⟩
    rw [← NNReal.coe_le_coe] at ht hu
    calc
      _ ≤ 2 + 2 * π * |t-u| := by nlinarith [abs_nonneg (t-u)]
      _ ≤ _ := (Real.log_le_iff_le_exp (by positivity)).mp ((v ρ t u).2.trans (by gcongr))

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
