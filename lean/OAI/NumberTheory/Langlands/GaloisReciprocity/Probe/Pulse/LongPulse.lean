module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.GammaGap
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse
import OAI.NumberTheory.Langlands.ArchBasic

/-!
# Long pulse limit

Take durations `n+1`, approximating a constant after weighting.
The normalized correlation tends to one at each point. Archimedean
cost differences tend to gamma gaps.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse

open Set Filter MeasureTheory
open scoped Topology ComplexConjugate

def mesh (d : ℝ) : Pulse where
  D := d
  a := (Ioc 0 d).indicator fun x => Real.exp (- (⌈x*d⌉₊ : ℝ) / d / 2)

def long (n : ℕ) : Pulse := mesh (n+1)

variable {d : ℝ}

lemma mesh_basic (hd : 0 < d) : (mesh d).Basic := by
  refine ⟨hd, Step.extend_indicator (Step.mem_Ioc 0 d) ?_,
    indicator_nonneg (fun _ _ => (Real.exp_pos _).le), support_indicator_subset ..⟩
  refine ⟨(fun j : ℕ => (j:ℝ) / d) '' (Iic ⌈d*d⌉₊), (finite_Iic _).image _, ?_⟩
  intro x hx y hy h
  have key j (hj : j ≤ ⌈d*d⌉₊) : ⌈x*d⌉₊ ≤ j ↔ ⌈y*d⌉₊ ≤ j := by
    simpa only [le_div_iff₀ hd, Nat.ceil_le] using h _ (mem_image_of_mem _ (mem_Iic.mpr hj))
  have c z (hz : z ∈ Ioc 0 d) : ⌈z*d⌉₊ ≤ ⌈d*d⌉₊ :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right hz.2 hd.le)
  dsimp only
  rw [le_antisymm ((key _ (c _ hy)).mpr le_rfl) ((key _ (c _ hx)).mp le_rfl)]

lemma mesh_bounds (hd : 0 < d) {x} (hx : x ∈ Ioc 0 d) :
    (mesh d).f x ∈ Icc (Real.exp (-1/d/2)) 1 := by
  simp only [f, mesh, indicator_of_mem hx, ← Real.exp_add]
  rw [mem_Icc, Real.exp_le_exp, Real.exp_le_one_iff]
  have h₁ := Nat.ceil_lt_add_one (mul_nonneg hx.1.le hd.le)
  have h₂ := Nat.le_ceil (x*d)
  generalize ⌈x*d⌉₊ = m at *
  constructor <;> field_simp <;> linarith

lemma mesh_energy_le (hd : 0 < d) : (mesh d).energy ≤ d := by
  rw [energy_eq]
  calc
    _ ≤ ∫ x, (Ioc 0 d).indicator (fun _ => (1:ℝ)) x := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
        ((integrable_indicator_iff measurableSet_Ioc).mpr
          (integrableOn_const measure_Ioc_lt_top.ne)) (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Ioc 0 d
      · rw [indicator_of_mem hx]
        exact pow_le_one₀ ((mesh_basic hd).f_nonneg x) (mesh_bounds hd hx).2
      · simp [f, mesh, hx]
    _ = d := by rw [integral_indicator measurableSet_Ioc, setIntegral_const,
      Real.volume_real_Ioc, sub_zero, max_eq_left hd.le]; simp

lemma mesh_corr_ge (hd : 0 < d) {t} (ht : 0 ≤ t) (ht' : t ≤ d) :
    (d-t) * Real.exp (-1/d) ≤ ((mesh d).corr t).re := by
  rw [corr_eq, Complex.ofReal_re]
  have h := mesh_basic hd
  calc
    _ = ∫ x, (Ioc 0 (d-t)).indicator (fun _ => Real.exp (-1/d)) x := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const,
        Real.volume_real_Ioc, sub_zero, max_eq_left (sub_nonneg.mpr ht'), smul_eq_mul]
    _ ≤ _ := by
      refine integral_mono_of_nonneg (ae_of_all _ (indicator_nonneg
        (fun _ _ => (Real.exp_pos _).le))) ?_ (ae_of_all _ fun x => ?_)
      · simpa using (h.input.corr_integrable h.input t).re
      by_cases hx : x ∈ Ioc 0 (d-t)
      · rw [indicator_of_mem hx]
        conv_lhs => rw [← add_halves (-1/d), Real.exp_add]
        exact mul_le_mul
          (mesh_bounds hd ⟨hx.1, hx.2.trans (sub_le_self _ ht)⟩).1
          (mesh_bounds hd ⟨add_pos_of_pos_of_nonneg hx.1 ht, le_sub_iff_add_le.mp hx.2⟩).1
          (Real.exp_pos _).le (h.f_nonneg _)
      · rw [indicator_of_notMem hx]
        exact mul_nonneg (h.f_nonneg _) (h.f_nonneg _)

lemma long_basic (n : ℕ) : (long n).Basic := mesh_basic (by positivity)

lemma long_D (n : ℕ) : (long n).D = n+1 := by simp [long, mesh]

lemma long_tendsto : Tendsto (fun n => (long n).D) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

lemma long_energy (n : ℕ) : 0 < (long n).energy := by
  have hd : (0:ℝ) < n+1 := by positivity
  apply lt_of_lt_of_le _ (mesh_corr_ge hd le_rfl hd.le)
  rw [sub_zero]
  positivity

lemma long_corr (t : ℝ) :
    Tendsto (fun n => ((long n).corr t).re / (long n).energy) atTop (𝓝 1) := by
  wlog ht : 0 ≤ t generalizing t
  · simpa only [corr_neg] using this (-t) (by linarith)
  have low : Tendsto (fun n =>
      (1 - t / (long n).D) * Real.exp (-1 / (long n).D)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := 1)).sub (long_tendsto.const_div_atTop t)).mul
      (long_tendsto.const_div_atTop (-1)).rexp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  · filter_upwards [long_tendsto.eventually (eventually_ge_atTop t)] with n hn
    have hd := (long_basic n).D_pos
    rw [one_sub_div hd.ne', div_mul_eq_mul_div]
    exact div_le_div₀ ((long_basic n).corr_re_nonneg _) (mesh_corr_ge hd ht hn)
      (long_energy n) (mesh_energy_le hd)
  · exact Eventually.of_forall fun n => (div_le_one (long_energy n)).mpr
      ((Complex.re_le_norm _).trans ((long_basic n).norm_corr_le t))

variable {p : Pulse}

lemma Basic.arch_sub (hp : p.Basic) (a : ℂ) :
    p.arch a - p.arch 0 = ∫ x in Ioi 0, gapFn a x * (p.corr x).re := by
  obtain ⟨_, _, hl⟩ := hp.weil.lip
  have hi (b : ℂ) : Integrable (archIntegrand b p.corr) (volume.restrict (Ioi 0)) :=
    archIntegrable_of_compact b hp.weil.continuous.measurable hp.weil.hasCompactSupport hl
  rw [arch, arch, neg_sub_neg, ← Complex.sub_re, archDist, archDist,
    add_sub_add_left_eq_sub, ← integral_sub (hi 0) (hi a)]
  refine (integral_re ((hi 0).sub (hi a))).symm.trans ?_
  congr 1
  ext x
  change (archIntegrand 0 p.corr x - archIntegrand a p.corr x).re = _
  rw [archIntegrand_eq, archIntegrand_eq, sub_sub_sub_cancel_right, add_zero, ← sub_mul,
    Complex.mul_re, corr_im, mul_zero, sub_zero]
  rfl

lemma Basic.arch_conj (hp : p.Basic) (a : ℂ) : p.arch (conj a) = p.arch a := by
  suffices p.arch (conj a) - p.arch 0 = p.arch a - p.arch 0 by linarith
  rw [hp.arch_sub, hp.arch_sub]
  simp [gapFn_eq]

lemma long_arch {a : ℂ} (ha : 0 ≤ a.re) :
    Tendsto (fun n => ((long n).arch a - (long n).arch 0) / (long n).energy)
      atTop (𝓝 (gap a)) := by
  simp_rw [(long_basic _).arch_sub, ← integral_div, mul_div_assoc]
  have hi := (integrable_gapFn ha).integrable
  refine tendsto_integral_of_dominated_convergence (fun x => ‖gapFn a x‖) ?_ hi.norm ?_ ?_
  · exact fun n => hi.aestronglyMeasurable.mul
      (((Complex.continuous_re.comp (long_basic n).weil.continuous).div_const _).aestronglyMeasurable)
  · intro n
    refine ae_of_all _ fun x => ?_
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [norm_div, Real.norm_of_nonneg (long_energy n).le, div_le_one (long_energy n)]
    exact (Complex.abs_re_le_norm _).trans ((long_basic n).norm_corr_le x)
  · refine ae_of_all _ fun x => ?_
    simpa using (long_corr x).const_mul (gapFn a x)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse
