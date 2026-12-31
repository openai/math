module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Flare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Oracles
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# The error at split primes

In our version, measurements may err arbitrarily at boundedly many primes
per log window. The stronger P1 sensor-gap estimate, uniform for *arbitrary*
power choices, leads to exact readings elsewhere.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard

open ArithmeticIntersections Sensors _root_.MeasureTheory TimeGroup _root_.Filter _root_.Topology

variable {B : Base} {F : GField}
variable {f : Family B F} {c : Additive (PicZero F)} {C : ℝ}

/-- Power charges at arbitrary first exits. -/
lemma gap_small (hf : f.Valid c C) {l} (hl : l ∈ Set.Ioc (0 : ℝ) 1)
    {x : ℝ} (hx : 0 < x) :
    ∀ᶠ p in cosparse, ∀ w ∈ crown B F p, ∀ a, f.gap 0 l w a < x := by
  classical
  apply cosparse_of_shell (C / x ^ 16)
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (eventually_ge_atTop C),
    eventually_ge_atTop 1] with j hj hj1 s hs
  let bad (w : FinPlace F) := ∃ a, x ≤ f.gap 0 l w a
  let W (p) := (crown B F p).filter bad
  let a w := if h : bad w then h.choose else 0
  have h := hf.power 0 (s.biUnion W) a hj hl (by
    intro w hw
    obtain ⟨p,hp,hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨rfl, -, hq⟩ := (crown_iff w).mp (Finset.mem_filter.mp hw).1
    rw [hq]
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    exact ⟨rfl, (hs _ hp).2.1, (hs _ hp).2.2.le.trans (by linarith)⟩)
  rw [le_div_iff₀ (by positivity), ← nsmul_eq_mul, ← Finset.sum_const]
  refine le_trans ?_ h
  rw [Finset.sum_biUnion]
  · refine Finset.sum_le_sum fun p hp => ?_
    have he := (hs p hp).1
    push Not at he
    obtain ⟨w, hw, hb⟩ := he
    have hw' : w ∈ W p := Finset.mem_filter.mpr ⟨hw, hb⟩
    refine le_trans ?_ (Finset.single_le_sum (fun _ _ => by positivity) hw')
    have bw : bad w := hb
    apply pow_le_pow_left₀ hx.le
    simpa [a, bw] using bw.choose_spec
  · have eq {p} {w} (hw : w ∈ W p) := ((crown_iff w).mp (Finset.mem_filter.mp hw).1).1
    intro p _ q _ hne
    exact Finset.disjoint_left.mpr fun _ hp hq => hne ((eq hp).symm.trans (eq hq))

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

private lemma separated (r : Lens B) (hf : f.Valid c C)
    {ε l : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) 1)
    (cost : 2 * (C * l) ≤ ε)
    (sep : 5 * ε ≤ dist (f.base 0) (f.base (0, c)))
    {p} {w : FinPlace F} (hw : w.p = p) (a : ℕ)
    (small : f.gap 0 l w a ≤ l * ε)
    {d} (hd : d = l * Sensors.time (0 : Z F) w)
    (long : 4 * C < w.toPlace.weight * (d * ε)) :
    ∃ e ∈ cell B F p w,
      d * (2 * ε) < rays f.register e d (f.base (0, c)) (f.base (a • Δ w)) := by
  let X := f.base 0
  let Y := f.base (0, c)
  let t := Sensors.time (0 : Z F) w
  have dpos : 0 < d := hd ▸ mul_pos hl.1 (time_pos 0 w)
  let μ := (B.prime p).law
  let u e := d * dist X Y - rays f.register (p := p) e d X Y
  have iu : Integrable u μ :=
    (continuous_const.sub (rays_cont ..)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let s := cell B F p w
  have hu : (∫ e in s, u e ∂μ) ≤ 4 * C := by
    refine (setIntegral_le_integral iu (.of_forall fun e =>
      sub_nonneg.mpr (r.le _ _ _ _ dpos))).trans ?_
    have l0 : 0 ∈ Set.Icc (0 : ℝ) 1 := by simp
    exact r.loss f.register p hf.neutral dpos
      (hf.rational 0 l0) (hf.rational (0,c) l0)
      (by simpa using hf.cheap 0 l0) (by simpa using hf.cheap (0,c) l0)
  by_contra! all
  have pt e (he : e ∈ s) :
      d * (2 * ε) - glare f 0 l w a e * t ≤ u e := by
    have hit := r.rays_glare 0 w a hf (Set.Ioc_subset_Icc_self hl) e dpos hd.le
    rw [zero_add] at hit
    have far := all e he
    rw [rays_symm] at far
    unfold u X Y
    unfold t
    linarith [r.tri _ e d (f.base 0) (f.base (a • Δ w)) (f.base (0,c)),
      mul_le_mul_of_nonneg_left cost dpos.le, mul_le_mul_of_nonneg_left sep dpos.le]
  have ig : IntegrableOn (fun e => glare f 0 l w a e * t) s μ :=
    ((glare_cont ..).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have lower := setIntegral_mono_on ((integrable_const _).sub' ig)
    iu.integrableOn (cell_meas _) pt
  rw [integral_sub (integrable_const _) ig, setIntegral_const, smul_eq_mul,
    integral_mul_const, r.glare_integral f 0 w a hw hl.1,
    (show μ.real s = w.toPlace.weight from B.prob_sector p w hw)] at lower
  have bound : f.gap 0 l w a * t ≤ d * ε :=
    (mul_le_mul_of_nonneg_right small (time_pos 0 w).le).trans (by rw [hd]; exact (by ring : _ = _).le)
  linarith [mul_le_mul_of_nonneg_left bound w.toPlace.weight_pos.le]

variable (report : FinPlace F → PicZero F → Prop)

/-- Compatibility of reported values with the displacement estimate
at each power, at every evaluation over the given place. -/
def Echo (B : Base) {F : GField} (report : FinPlace F → PicZero F → Prop) : Prop :=
  ∀ {f : Family B F} {c} {C : ℝ}, 0 < C → f.Valid c C →
    ∀ ε > (0 : ℝ), ∃ k > (0 : ℝ), ∀ᶠ p in cosparse, ∀ w ∈ crown B F p,
      ∀ g, report w g → ∀ e ∈ cell B F p w, ∀ (a : ℕ), ∀ d > 0, d ≤ k * logPrime p →
        rays f.register e d (f.base (0,c))
          (f.base ((0,c) + a • (logPrime p, Additive.ofMul g))) ≤ d * ε

private lemma avoid (r : Lens B) (hf : f.Valid c C) (hC : 0 < C)
    (he : Echo B report) :
    ∃ V ∈ 𝓝 c.toMul, ∀ᶠ p in cosparse, ∀ w ∈ crown B F p,
      ∀ g, report w g → ∀ a : ℕ, (PicZero.prime w / g) ^ a ∉ V := by
  obtain ⟨ε, hε, sep⟩ : ∃ ε > (0 : ℝ), 5 * ε ≤ dist (f.base 0) (f.base (0,c)) :=
    ⟨_, div_pos (dist_pos.mpr (Ne.symm hf.sep)) (by norm_num : (0:ℝ) < 5), by linarith⟩
  let t (x : PicZero F) : Z F := (0, c - Additive.ofMul x)
  have tt : Tendsto t (𝓝 c.toMul) (𝓝 0) := by
    change Tendsto (fun x => (0, c - x) : Additive (PicZero F) → Z F) (𝓝 c) (𝓝 (0, 0))
    simpa using (show Tendsto (fun x => (0, c - x) : Additive (PicZero F) → Z F) (𝓝 c)
      (𝓝 (0, c - c)) from tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.sub tendsto_id))
  refine ⟨{x | ∀ z, dist (f.base (z + t x)) (f.base z) < ε},
    tt.eventually (hf.cont ε hε), ?_⟩
  obtain ⟨k, hk, hit⟩ := he hC hf ε hε
  obtain ⟨l, hl0, hl⟩ := exists_between (show 0 < min 1 (min (k * 8) (ε / (2*C))) by positivity)
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀ (by positivity)] at hl
  have hl' : l ∈ Set.Ioc (0 : ℝ) 1 := ⟨hl0, hl.1.le⟩
  let d p := (l / 8) * logPrime p
  have long : Tendsto (fun p => (Module.finrank ℚ F : ℝ)⁻¹ * (d p * ε)) cosparse atTop :=
    (((tendsto_logPrime.mono_left cosparse_le_cofinite).const_mul_atTop
      (show 0 < l/8 by positivity)).atTop_mul_const hε).const_mul_atTop
        (inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
  filter_upwards [hit, long.eventually (eventually_gt_atTop (4*C)),
    gap_small hf hl' (mul_pos hl0 hε)] with p hp len small w hw g hg a close
  obtain ⟨rfl, ret, q⟩ := (crown_iff w).mp hw
  rw [← split_weight B F ret q] at len
  have dt : d w.p = l * Sensors.time (0 : Z F) w := by
    simp [d, Sensors.time, q, logPrime]
    ring
  have dpos : 0 < d w.p := dt ▸ mul_pos hl0 (time_pos _ _)
  obtain ⟨e, he', far⟩ := separated r hf hl' (by linarith [hl.2.2]) sep
    rfl a (small w hw a).le dt len
  have hit' := hp w hw g hg e he' a (d w.p) dpos
    (mul_le_mul_of_nonneg_right (by linarith [hl.2.1]) (logPrime_pos _).le)
  have near := close (a • Δ w)
  have eq : a • Δ w + t ((PicZero.prime w / g) ^ a) =
      (0, c) + a • (logPrime w.p, Additive.ofMul g) := by
    apply Prod.ext
    · simp [t, Δ, q, logPrime]
    · simp [t, Δ, smul_sub]
      abel
  rw [eq] at near
  refine (not_le_of_gt far) ((r.tri _ e _ _ (f.base ((0, c) + a • (logPrime w.p, Additive.ofMul g))) _).trans ?_)
  exact (add_le_add hit' ((r.le _ e _ _ dpos).trans
    (mul_le_mul_of_nonneg_left near.le dpos.le))).trans (by linarith)

theorem error_exact (r : Lens B) (hv : B.Valid) (sensors : Sensors.Picard)
    (he : Echo B report) :
    ∀ᶠ p in cosparse, ∀ w ∈ crown B F p, ∀ g, report w g → g = PicZero.prime w := by
  let D p x := ∃ w ∈ crown B F p, ∃ g, report w g ∧ x = PicZero.prime w / g
  have h := eventually_nss (l := cosparse) D (by
    intro y hy
    obtain ⟨C, hC, h⟩ := sensors F (Additive.ofMul y) hy
    obtain ⟨f, hf⟩ := h B hv
    obtain ⟨V, hV, h⟩ := avoid report r hf (lt_of_lt_of_le zero_lt_one hC) he
    exact ⟨V, hV, h.mono fun p hp x ⟨w, hw, g, hg, e⟩ => e.symm ▸ hp w hw g hg⟩)
  filter_upwards [h] with p hp w hw g hg
  exact (div_eq_one.mp (hp _ ⟨w, hw, g, hg, rfl⟩)).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
