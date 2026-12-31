module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.RawGeometry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Marginal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.IsProfile.Profile
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.FarExact

/-! # Uniform slice bound at far primes -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open Langlands
open Langlands.TimeGroup Filter _root_.MeasureTheory Set
open scoped ENNReal

variable {G : Ground} [G.Places] [G.Marginal] {p : Nat.Primes} {χ : G.Pt}

private theorem slice_pos (hp : G.place χ = some p) (n : ℤ)
    (t : ℝ) (ht : t = n * Real.log p.val) (h : 0 < t) :
    G.contact χ {d | d.1.toAdd = t} = ENNReal.ofReal (Real.log p.val) := by
  let g := ({t} : Set ℝ).indicator (fun _ => (1 : ℝ≥0∞))
  have mg : Measurable g := measurable_const.indicator (measurableSet_singleton _)
  have v x (hx : x ≤ 0) : g x = 0 :=
    indicator_of_notMem (show x ∉ ({t} : Set ℝ) from (hx.trans_lt h).ne) _
  have e : G.contact χ {d | d.1.toAdd = t} = ∫⁻ d, g d.1.toAdd ∂G.contact χ := by
    have s : MeasurableSet {d : G.Z | d.1.toAdd = t} :=
      (isClosed_eq continuous_fst.toAdd continuous_const).measurableSet
    change _ = ∫⁻ d, {d : G.Z | d.1.toAdd = t}.indicator (fun _ => 1) d ∂G.contact χ
    rw [lintegral_indicator s, setLIntegral_const, one_mul]
  rw [e, Marginal.finite mg v hp, tsum_eq_single n]
  · simp [g, ← ht]
  · intro m hm
    have : m * Real.log p.val ≠ t := by
      rw [ht, Ne, mul_left_inj' (log_prime_pos p).ne']
      exact_mod_cast hm
    simp [g, this]

variable [G.LambdaRules] [G.OrbitRules]

theorem slice_le (hp : G.place χ = some p) {t : ℝ}
    (he : ∃ z : G.Z, z • χ = χ ∧ z.1.toAdd = t) (ht : t ≠ 0) :
    G.contact χ {d | d.1.toAdd = t} ≤ ENNReal.ofReal (Real.log p.val) := by
  obtain ⟨n, hn⟩ := (OrbitRules.time_finite _ _ hp t).mp he
  rcases lt_or_gt_of_ne ht with h | h
  swap; · exact (slice_pos hp n _ hn h).le
  rw [← slice_pos hp (-n) (-t) (by simp [hn]) (by linarith)]
  let s (u : ℝ) := {d : G.Z | d.1.toAdd = u}
  have m u : MeasurableSet (s u) := (isClosed_eq continuous_fst.toAdd continuous_const).measurableSet
  have eq u : G.contact χ (s u) = ∫⁻ d, (s u).indicator (fun _ => 1) d ∂G.contact χ := by
    rw [lintegral_indicator (m _), setLIntegral_const, one_mul]
  rw [eq, eq, ← LambdaRules.symmetry χ (measurable_const.indicator (m t))]
  apply lintegral_mono
  intro d
  dsimp only
  by_cases hd : d⁻¹ ∈ s t
  · have : d ∈ s (-t) := by simpa [s, neg_eq_iff_eq_neg] using hd
    rw [indicator_of_mem hd, indicator_of_mem this, mul_one]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
      (le_of_eq_of_le (show d⁻¹.1.toAdd = t from hd) h.le))
  · rw [indicator_of_notMem hd, mul_zero]; exact zero_le

open scoped Pointwise

theorem eventually_D_bound [G.Shrinking] {u : Pattern G.Z} (hu : u.IsProfile) :
    ∀ᶠ p in cofinite, ∃ r : ℝ, 0 < r ∧
      ∀ x y χ, G.place χ = some p → u (x / y) = 0 →
        G.D u x y χ < ENNReal.ofReal (scale x * r) := by
  obtain ⟨q, f, -, qf⟩ := hu.smooth
  obtain ⟨b, hb⟩ := (u.isCompact.image hu.cutoff.continuous).bddAbove
  have ub z : u z ≤ max 0 b := by
    by_cases hz : z ∈ u.carrier
    · exact le_max_of_le_right (hb ⟨_, hz, rfl⟩)
    · rw [u.of_notMem hz]; exact le_max_left ..
  filter_upwards [eventually_trivial (G := G) q,
    eventually_time_lt (u.isCompact.inv.mul u.isCompact)] with p ht hb'
  have hn : 0 ≤ max 0 b * Real.log p.val := mul_nonneg (le_max_left ..) (log_prime_pos p).le
  refine ⟨_ + 1, add_pos_of_nonneg_of_pos hn one_pos, ?_⟩
  intro x y χ hp e
  rw [D, ENNReal.ofReal_mul (scale_pos _).le]
  apply ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (scale_pos _)).ne' (by simp)
  apply lt_of_le_of_lt _ ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hn).mpr (lt_add_one _))
  by_cases h : ∃ z, z • χ = χ ∧ u (x * z / y) ≠ 0
  swap
  · push Not at h
    apply le_trans _ zero_le
    rw [← lintegral_zero (μ := G.contact χ)]
    apply lintegral_mono_ae
    filter_upwards [LambdaRules.fixes χ] with d hd
    simp [h d hd]
  obtain ⟨z, hz, pos⟩ := h
  have mem : x * z / y ∈ u.carrier := by_contra fun k => pos (u.of_notMem k)
  have nz : z.1.toAdd ≠ 0 := by
    intro he
    apply pos
    rw [qf, Function.comp_apply, map_div, map_mul, ht χ hp z hz he, mul_one]
    rwa [qf, Function.comp_apply, map_div] at e
  rw [ENNReal.ofReal_mul (le_max_left ..)]
  apply le_trans _ (mul_le_mul' le_rfl (slice_le hp ⟨_,hz,rfl⟩ nz))
  have s : MeasurableSet {d : G.Z | d.1.toAdd = z.1.toAdd} :=
    (isClosed_eq continuous_fst.toAdd continuous_const).measurableSet
  rw [← setLIntegral_const, ← lintegral_indicator s]
  apply lintegral_mono_ae
  filter_upwards [LambdaRules.fixes χ] with d hd
  by_cases m : x * d / y ∈ u.carrier
  · have h0 : (z⁻¹ * d).1.toAdd = 0 := by
      refine time_zero hp (by rw [mul_smul, hd, inv_smul_eq_iff, hz]) ?_
      convert hb' _ (mul_mem_mul (inv_mem_inv.mpr mem) m) using 2
      simp only [Prod.fst_mul, Prod.fst_div, Prod.fst_inv, toAdd_mul, toAdd_div, toAdd_inv]
      ring
    have : d ∈ {d : G.Z | d.1.toAdd = z.1.toAdd} := by simpa [neg_add_eq_sub, sub_eq_zero] using h0
    rw [indicator_of_mem this]
    exact ENNReal.ofReal_le_ofReal (ub _)
  · simp [u.of_notMem m]
