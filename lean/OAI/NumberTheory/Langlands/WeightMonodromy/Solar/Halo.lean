module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Shop
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Slice
import OAI.Analysis.Langlands.Square.Slice
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Deck
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# From blades to indicator masks

Angular assembly: sum the four blades at each n. Their shadows are
bounded by the four matching pieces of our closed-open interval image,
and converge to those pieces. The blade-fee sum accounts for a leading
house charge computed in the same coordinates, plus logarithmic overhead.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open _root_.MeasureTheory Filter Analysis.Langlands.Square MT Set Real Topology

lemma disk_mask (a b : ℝ) : Mask (diskImage a b) (Icc a b) := by
  apply mask_of_memLp (narrow_Icc (le_refl _))
  · have hm : Measurable (diskImage a b) :=
      (measurable_const.indicator measurableSet_Ico).comp measurable_snd
    apply memLp_top_of_bound hm.aestronglyMeasurable 1
    filter_upwards with x
    unfold diskImage
    by_cases h : x.2 ∈ Ico a b <;> simp [h]
  · filter_upwards with x
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  · filter_upwards with x hx
    exact Ico_subset_Icc_self (mem_of_indicator_ne_zero hx)

lemma disk_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    diskImage a b + diskImage b c = diskImage a c := by
  funext x
  simp only [Pi.add_apply, diskImage]
  rw [← Ico_union_Ico_eq_Ico hab hbc, indicator_union_of_disjoint Ico_disjoint_Ico_same]

lemma integral_disk {a b : ℝ} (hab : a ≤ b) :
    ∫ x, diskImage a b x ∂rays = b - a := by
  unfold diskImage rays
  rw [integral_fun_snd, integral_indicator_const _ measurableSet_Ico]
  simp [volume_real_Ico, sub_nonneg.mpr hab]

lemma disk_sq (a b : ℝ) (x : Xi) : (diskImage a b x) ^ 2 = diskImage a b x := by
  unfold diskImage
  by_cases h : x.2 ∈ Ico a b <;> simp [h]

namespace Slice

variable (s : Slice)

def fan (n : ℕ) (f : Face) : Image := shadow (s.blade n f).pulse

def halo (n : ℕ) : Image := ∑ f : Face, s.fan n f

lemma fan_nonneg (n : ℕ) (f : Face) (x : Xi) : 0 ≤ s.fan n f x :=
  div_nonneg (Blade.pulse_nonneg ..) (radius_pos x).le

lemma fan_mem {n : ℕ} {f : Face} {x : Xi}
    (hx : x.1 ∈ arcOpen) (h : 0 < s.fan n f x) :
    f = x.1.1 ∧ x.2 ∈ Ioo s.a s.b := by
  have hp : 0 < (s.blade n f).pulse (coord x) :=
    (div_pos_iff_of_pos_right (radius_pos x)).mp h
  have hr := (s.blade n f).radius hp
  rw [D_coord (arcOpen_subset_arc hx)] at hr
  constructor
  · by_contra hf
    have p := mul_lt_mul_of_pos_left (proj_dir_lt f hx hf) (radius_pos x)
    rw [mul_one, ← proj_smul] at p
    exact p.ne hr.symm
  · have p := ((s.blade n f).pulse_pos_iff.mp hp).1
    rw [← hr, blade_c] at p
    simpa [radius, blade, and_comm] using p

lemma fan_le (n : ℕ) (f : Face) {x : Xi} (hx : x.1 ∈ arcOpen) :
    s.fan n f x ≤ diskImage s.a s.b x := by
  by_cases h : 0 < s.fan n f x
  · have hm := Ioo_subset_Ico_self (s.fan_mem hx h).2
    rw [diskImage, indicator_of_mem hm]
    exact (div_le_one (radius_pos x)).mpr
      ((Blade.pulse_le ..).trans_eq (D_coord (arcOpen_subset_arc hx)))
  · exact (le_of_not_gt h).trans (indicator_nonneg (fun _ _ => zero_le_one) _)

lemma fan_meas (n : ℕ) (f : Face) : Measurable (s.fan n f) :=
  ((s.blade n f).measurable_pulse.comp continuous_coord.measurable).div
    continuous_radius.measurable

lemma fan_mask (n : ℕ) (f : Face) : Mask (s.fan n f) (Icc s.a s.b) :=
  (disk_mask ..).of_le (s.fan_meas n f).aemeasurable
    (Eventually.of_forall (s.fan_nonneg n f))
    (ae_rays.mono fun _ hx => s.fan_le n f hx)

lemma halo_eq (n : ℕ) {x : Xi} (hx : x.1 ∈ arcOpen) :
    s.halo n x = s.fan n x.1.1 x := by
  unfold halo
  rw [Finset.sum_apply, Finset.sum_eq_single x.1.1]
  · intro f _ h
    exact (s.fan_nonneg ..).eq_or_lt.resolve_right
      (fun hp => h (s.fan_mem hx hp).1) |>.symm
  · simp

lemma halo_le (n : ℕ) : s.halo n ≤ᵐ[rays] diskImage s.a s.b :=
  ae_rays.mono fun _ hx => (s.halo_eq n hx).le.trans (s.fan_le n _ hx)

lemma halo_top (n : ℕ) : TopLE (s.halo n) 1 := by
  filter_upwards [s.halo_le n] with x hx
  apply hx.trans
  by_cases h : x.2 ∈ Ico s.a s.b <;> simp [diskImage, h]

lemma full_eventually {x : Xi} (hx : x.1 ∈ arcOpen) (hm : x.2 ∈ Ioo s.a s.b) :
    ∀ᶠ n in atTop, s.halo n x = 1 := by
  let r := radius x
  let v := r * x.1.2
  have hv : |v| < r := by
    dsimp only [v]
    rw [abs_mul, abs_of_pos (radius_pos x)]
    exact (mul_lt_of_lt_one_right (radius_pos x) (mem_arcOpen.mp hx))
  let g := min (min (r - exp (-s.b)) (exp (-s.a) - r)) (min (r + v) (r - v))
  have hg : 0 < g := by
    apply lt_min (lt_min ?_ ?_)
    · rw [abs_lt] at hv
      exact lt_min (by linarith [hv.1]) (by linarith [hv.2])
    · exact sub_pos.mpr (exp_lt_exp.mpr (neg_lt_neg hm.2))
    · exact sub_pos.mpr (exp_lt_exp.mpr (neg_lt_neg hm.1))
  obtain ⟨k, hk⟩ := exists_nat_gt (r / g)
  filter_upwards [eventually_ge_atTop k] with n hn
  let b := s.blade n x.1.1
  have eu : b.u (coord x) = r := by
    simp only [mul_one, Blade.u, b, blade, coord, proj_smul, proj_dir, r]
  have ev : b.v (coord x) = v := by
    simp only [Blade.v, b, blade, coord, proj_smul, proj_next_dir, v, r]
  rw [s.halo_eq n hx]
  apply (div_eq_one_iff_eq (radius_pos x).ne').mpr
  change b.pulse (coord x) = r
  unfold Blade.pulse Blade.rim
  rw [eu, ev, s.blade_c]
  change max (min r ((n+1 : ℝ) * g)) 0 = r
  have large : r ≤ (n+1 : ℝ) * g :=
    (div_le_iff₀ hg).mp
      (hk.le.trans ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))
  rw [min_eq_left large, max_eq_left (radius_pos x).le]

lemma tends_halo : ∀ᵐ x ∂rays, Tendsto (fun n => s.halo n x) atTop
    (𝓝 (diskImage s.a s.b x)) := by
  have av : ∀ᵐ x ∂rays, x.2 ≠ s.a :=
    measurePreserving_snd.quasiMeasurePreserving.ae (show ∀ᵐ x ∂volume, x ≠ s.a by simp [ae_iff])
  filter_upwards [ae_rays, av] with x hx ne
  apply tendsto_const_nhds.congr'
  by_cases hm : x.2 ∈ Ico s.a s.b
  · filter_upwards [s.full_eventually hx ⟨hm.1.lt_of_ne ne.symm, hm.2⟩] with n hn
    rw [diskImage, indicator_of_mem hm, hn]
  · filter_upwards with n
    rw [s.halo_eq n hx]
    apply le_antisymm _ (s.fan_le n _ hx)
    rw [diskImage, indicator_of_notMem hm]
    exact s.fan_nonneg ..

lemma total_disk :
    ∫ x, diskImage s.a s.b x / radius x ∂rays = exp s.b - exp s.a := by
  calc
    _ = ∫ x : Xi, (Ico s.a s.b).indicator exp x.2 ∂rays := by
      congr 1
      funext x
      by_cases h : x.2 ∈ Ico s.a s.b <;> simp [diskImage, h, radius, exp_neg]
    _ = _ := by
      rw [rays, integral_fun_snd, integral_indicator measurableSet_Ico,
        integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le s.lt.le, integral_exp]
      simp

lemma total_disk_int : Integrable (fun x => diskImage s.a s.b x / radius x) rays := by
  apply not_imp_comm.mp integral_undef
  rw [s.total_disk]
  exact (sub_pos.mpr (exp_lt_exp.mpr s.lt)).ne'

lemma charge_sum (n : ℕ) :
    (∑ f : Face, ∫ z, (s.blade n f).pulse z ∂Bose.slice) ≤ area * (exp s.b - exp s.a) := by
  let q (f : Face) := (s.blade n f).pulse
  have qm (f) : Measurable (q f) := Blade.measurable_pulse _
  rw [← integral_finsetSum _ (fun _ _ => Blade.integrable_pulse _),
    integral_slice (Finset.measurable_fun_sum _ fun f _ => qm f)]
  apply mul_le_mul_of_nonneg_left _ area_pos.le
  rw [← s.total_disk]
  apply integral_mono_of_nonneg _ s.total_disk_int
  · filter_upwards [s.halo_le n] with x hx
    rw [sq, ← div_div, Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (radius_pos x).le
    unfold halo at hx
    rw [Finset.sum_apply] at hx
    exact hx
  · filter_upwards with x
    exact div_nonneg (Finset.sum_nonneg (fun _ _ => Blade.pulse_nonneg ..)) (sq_nonneg _)

lemma fee_sum (n : ℕ) {L : ℝ} (hL : 0 ≤ L)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (h : d / 10 ≤ s.b - s.a) :
    (∑ f : Face, (s.blade n f).fee (L + 2) / area) ≤
      (L + 10 ^ 7 * log (4 / d)) * (exp s.b - exp s.a) := by
  apply le_trans _ (s.absorb L hd hd' h)
  let r := 60000 * log (2 / s.w) * s.w * area / exp (-s.b)
  change ∑ f : Face, ((L+2) * (∫ z, (s.blade n f).pulse z ∂Bose.slice) + r) / area ≤ _
  rw [← Finset.sum_div, div_le_iff₀ area_pos, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  calc
    _ ≤ (L+2) * (area * (exp s.b - exp s.a)) + (4:ℕ) * r := by
      gcongr
      exact s.charge_sum n
    _ = _ := by dsimp [r]; ring

end Slice

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
