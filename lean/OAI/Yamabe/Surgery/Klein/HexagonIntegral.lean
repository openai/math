module

public import OAI.Yamabe.Surgery.Klein.BasicDefinitions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

namespace OAI

/-!
# Klein hexagon density integral

The hexagon `|x|, |y|, |x+y| ≤ 1` is regular and right-angled in the Klein model
(in skew coordinates with axes at angle 60°). Here we compute its hyperbolic area
directly as an integral by slicing at fixed x.
-/

open MeasureTheory Set

noncomputable section
namespace Yamabe.Surgery.Klein.HexIntegral

private def hex : Set (ℝ × ℝ) :=
  {w | |w.1| ≤ 1 ∧ |w.2| ≤ 1 ∧ |w.1 + w.2| ≤ 1}

private theorem compact_hex : IsCompact hex := by
  refine (isCompact_Icc (a := (-1, -1)) (b := (1, 1))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_fst.abs continuous_const).inter
      ((isClosed_le continuous_snd.abs continuous_const).inter
        (isClosed_le (continuous_fst.add continuous_snd).abs continuous_const))
  · intro w hw
    rcases abs_le.mp hw.1 with ⟨hx, hx'⟩
    rcases abs_le.mp hw.2.1 with ⟨hy, hy'⟩
    exact ⟨⟨hx, hy⟩, hx', hy'⟩

-- Vertical slices: at x, coordinate z = 2y + x runs from -(2-|x|) to 2-|x|
private def z (x y : ℝ) : ℝ := 2*y + x

private theorem slice (x y : ℝ) :
    (x, y) ∈ hex ↔ |x| ≤ 1 ∧ |z x y| ≤ 2 - |x| := by
  change |x| ≤ 1 ∧ _ ↔ _
  apply and_congr_right
  intro _
  dsimp [z]
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, abs_le, abs_le, abs_le]
    grind
  · rw [abs_of_nonneg h, abs_le, abs_le, abs_le]
    grind

-- Denominators (D = 3−x²−y²−(x+y)²)
private def B (x : ℝ) : ℝ := 2 - x^2
private def D (x y : ℝ) : ℝ := (3 * B x - (z x y)^2) / 2
private def Q (x : ℝ) : ℝ := (3 * B x - (2 - x)^2) / 2
private def inner (w : ℝ × ℝ) : ℝ := 3 / √(D w.1 w.2)^3
private def outer (x : ℝ) : ℝ := 2 * (2 - x) / (B x * √(Q x))

private theorem B_pos {x : ℝ} (hx : |x| ≤ 1) : 0 < B x := by
  rcases abs_le.mp hx with ⟨hl, hr⟩
  unfold B
  nlinarith

private theorem Q_pos {x : ℝ} (hx : x ∈ Icc 0 1) : 0 < Q x := by
  rcases hx with ⟨hl, hr⟩
  unfold Q B
  nlinarith

private theorem D_pos {x y : ℝ} (h : (x, y) ∈ hex) : 0 < D x y := by
  obtain ⟨hx, hz⟩ := (slice _ _).mp h
  apply lt_of_lt_of_le (Q_pos ⟨abs_nonneg x, hx⟩)
  unfold Q D B
  rw [sq_abs]
  gcongr 2
  simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2

private theorem inner_cts : ContinuousOn inner hex := by
  unfold inner
  refine continuousOn_const.div ?_ ?_
  · unfold D z B
    fun_prop
  · intro w hw
    have := D_pos (show (w.1, w.2) ∈ hex from hw)
    positivity

private theorem outer_cts : ContinuousOn outer (Icc 0 1) := by
  unfold outer
  refine ContinuousOn.div (by fun_prop) ?_ ?_
  · unfold Q B
    fun_prop
  · intro x hx
    have := Q_pos hx
    have := B_pos (by rw [abs_of_nonneg hx.1]; exact hx.2)
    positivity

private theorem inner_deriv {x y : ℝ} (h : (x, y) ∈ hex) :
    HasDerivAt (fun y ↦ z x y / √(D x y) / B x) (inner (x, y)) y := by
  have hb := B_pos h.1
  have hd := D_pos h
  have hz : HasDerivAt (z x) 2 y := by
    simpa only [mul_one] using! ((hasDerivAt_id' y).const_mul 2).add_const x
  have d : HasDerivAt (D x) (-2 * z x y) y :=
    (((hz.pow 2).const_sub (3 * B x)).div_const 2).congr_deriv (by ring)
  refine ((hz.div (d.sqrt hd.ne') (by positivity)).div_const _).congr_deriv ?_
  dsimp [inner]
  field_simp
  rw [Real.sq_sqrt hd.le]
  unfold D
  ring

private theorem outer_deriv {x : ℝ} (hx : x ∈ Icc 0 1) :
    HasDerivAt (fun x ↦ 2 * Real.arctan ((x-1) / √(Q x))) (outer x) x := by
  have hq := Q_pos hx
  have hb := B_pos (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have d : HasDerivAt Q (2 - 4*x) x := by
    have dx := hasDerivAt_id' x
    exact (((((dx.pow 2).const_sub 2).const_mul 3).sub ((dx.const_sub 2).pow 2)).div_const
      2).congr_deriv (by ring)
  have h := ((hasDerivAt_id' x).sub_const 1).div (d.sqrt hq.ne') (by positivity)
  refine (h.arctan.const_mul 2).congr_deriv ?_
  dsimp [outer]
  field_simp
  rw [Real.sq_sqrt hq.le]
  unfold Q B
  ring

private theorem inner_slice (x : ℝ) :
    ∫ y, hex.indicator inner (x, y) =
    (Icc (-1) 1).indicator (fun x => outer |x|) x := by
  by_cases hx : x ∈ Icc (-1) 1
  · rw [indicator_of_mem hx]
    have hax := abs_le.mpr hx
    let a := (-(2 - |x|) - x) / 2
    let b := ((2 - |x|) - x) / 2
    have hl : a ≤ b := by dsimp [a, b]; linarith
    have hs (y : ℝ) : (x, y) ∈ hex ↔ y ∈ Icc a b := by
      rw [slice, and_iff_right hax, abs_le]
      dsimp [z, a, b, mem_Icc]
      constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
    have eq : (fun y => hex.indicator inner (x, y)) =
        (Icc a b).indicator (fun y => inner (x, y)) := by funext y; simp [indicator, hs]
    rw [eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hl]
    let F (y : ℝ) := z x y / √(D x y) / B x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)]
    · dsimp [F, D, outer, Q, B]
      rw [show z x a = -(2 - |x|) by unfold z; dsimp [a]; ring,
        show z x b = 2 - |x| by unfold z; dsimp [b]; ring, neg_sq, sq_abs, ← div_div]
      ring
    · rw [uIcc_of_le hl]
      exact fun y hy => inner_deriv ((hs y).mpr hy)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hl]
      exact inner_cts.comp' (by fun_prop) (fun y hy => (hs y).mpr hy)
  · rw [indicator_of_notMem hx]
    have (y : ℝ) : (x, y) ∉ hex := fun h => hx (abs_le.mp h.1)
    simp [this]

private theorem outer_integral :
    ∫ x in (-1 : ℝ)..1, outer |x| = Real.pi := by
  have hi : IntervalIntegrable (fun x => outer |x|) volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact outer_cts.comp' (by fun_prop) (fun _ h => ⟨abs_nonneg _, abs_le.mpr h⟩)
  have hl : IntervalIntegrable (fun x => outer |x|) volume (-1) 0 :=
    hi.mono_set (by simp; exact Icc_subset_Icc le_rfl (by norm_num))
  have hr : IntervalIntegrable (fun x => outer |x|) volume 0 1 :=
    hi.mono_set (by simp; exact Icc_subset_Icc (by norm_num) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr]
  have hpos : ∫ x in (0 : ℝ)..1, outer |x| = Real.pi / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ 2 * Real.arctan ((x-1) / √(Q x)))]
    · norm_num [Q, B, Real.arctan_neg, Real.arctan_one]
      ring
    · rw [uIcc_of_le (by norm_num)]
      intro x hx
      rw [abs_of_nonneg hx.1]
      exact outer_deriv hx
    · exact hr
  have hneg : ∫ x in (-1 : ℝ)..0, outer |x| = Real.pi / 2 := by
    simpa [hpos] using (intervalIntegral.integral_comp_neg (a := 0) (b := 1)
      (fun x => outer |x|)).symm
  rw [hneg, hpos]
  ring

private theorem integral : ∫ w in hex, inner w = Real.pi := by
  rw [← integral_indicator compact_hex.measurableSet]
  change ∫ w, _ ∂volume.prod volume = _
  rw [integral_prod]
  · simp_rw [inner_slice]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num)]
    exact outer_integral
  · rw [integrable_indicator_iff compact_hex.measurableSet]
    exact inner_cts.integrableOn_compact compact_hex

private theorem hex_eq : Klein.hex = hex := by
  ext w
  simp [-neg_add_rev, Klein.hex, Fin.forall_fin_succ, q, hex, show -w.1 - w.2 = -(w.1+w.2) by ring]

public theorem integral_density :
    ∫ w in Klein.hex, T w ^ 3 / √3 = Real.pi := by
  rw [hex_eq, ← integral]
  apply setIntegral_congr_fun compact_hex.measurableSet
  rintro ⟨x, y⟩ h
  dsimp [inner, T, dot]
  have hd := D_pos h
  rw [show 1 - _ = D x y / 3 by unfold D B z; ring, Real.sqrt_div hd.le]
  field_simp
  rw [Real.sq_sqrt (by norm_num)]

public theorem null (i : Fin 3) {c : ℝ} (hc : c ≠ 0) : volume {w | q i w = c} = 0 := by
  let L : AffineSubspace ℝ (ℝ × ℝ) :=
    ⟨{w | q i w = c}, by
      intro r x y z hx hy hz
      change q i (r • (x-y) + z) = c
      calc
        _ = r * (q i x - q i y) + q i z := by
          unfold q
          split_ifs <;> simp [smul_eq_mul]
          ring
        _ = c := by
          dsimp at hx hy hz
          rw [hx, hy, hz, sub_self, mul_zero, zero_add]⟩
  refine Measure.addHaar_affineSubspace (volume.prod volume) L (fun h => hc ?_)
  have : q i 0 = c := show (0 : ℝ × ℝ) ∈ L from by rw [h]; trivial
  simpa [q] using this.symm

end Yamabe.Surgery.Klein.HexIntegral

end

end OAI
