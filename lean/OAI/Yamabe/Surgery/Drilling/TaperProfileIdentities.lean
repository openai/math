module

public import OAI.Yamabe.Surgery.Drilling.TaperData
import OAI.Yamabe.Surgery.Drilling.TaperInterpolation
import OAI.Yamabe.Surgery.Drilling.TaperCigarProfile

/-!
The tapered coframe agrees with the flat model at the start and with the
standard disk bundle near the axis at the end. Its volume density and torus
frame satisfy bounds throughout the interpolation.
-/

namespace OAI

namespace Yamabe.Surgery.Drilling.Taper

open Yamabe.TorusCap Real Set
open scoped ContDiff

open Profiles

private theorem old : DiskBundle.Profile .old (DiskBundle.profile .old) :=
  CigarProfile.profile_spec .old

public theorem profile_start :
    ∀ {R t r : ℝ}, 1 ≤ R → (t ≤ 0 ∨ 6 ≤ r) →
      profile R t r = flatProfile R r := by
  intro R t r hR h
  rcases h with h | h
  · obtain ⟨h₁, h₂, h₃⟩ := phases_zero h
    simp [profile_def, flatProfile, flatMatrix, Profiles.frame, blend, h₁, axial, h₂,
      torusScale, h₃, shape_zero]
  · have ha : axial R t r = 1 := by
      simp [axial, bump_outer (show 4 ≤ r by linarith)]
    simp [profile_def, flatProfile, flatMatrix, Profiles.frame, blend_outer h, ha,
      torusScale_outer hR (show 3.5 ≤ r by linarith), shape_zero]

public theorem solder_start :
    ∀ {R t : ℝ} {w : ℂ × CoreTorus}, 1 ≤ R → (t ≤ 0 ∨ 6 ≤ ‖w.1‖) →
      solder R t w = flat R w := by
  intro R t w hR h
  rw [solder, profile_start hR h]
  rfl

private theorem hex_eq : hex = DiskBundle.coreFrame .old := by
  apply ContinuousLinearMap.ext
  intro v
  simp [hex, entryMatrix, DiskBundle.coreFrame, DiskBundle.firstLongitudeLength, DiskBundle.secondLongitudeLength]

public theorem profile_end :
    ∀ {R t r : ℝ}, 1 ≤ R → 1 ≤ t → r ≤ 5 / 4 →
      profile R t r = DiskBundle.cigar .old r := by
  intro R t r hR ht hr
  obtain ⟨h₁, _, h₃⟩ := phases_one ht
  simp [profile_def, Profiles.frame, blend_inner (show r ≤ 5 by linarith), h₁, axial,
    bump_inner (show r ≤ 2 by linarith),
    torusScale_inner hR (show r ≤ 2.5 by linarith), h₃, shape_one, hex_eq, DiskBundle.cigar,
    DiskBundle.cigarSpeed]

public theorem solder_end :
    ∀ {R t : ℝ} {w : ℂ × CoreTorus}, 1 ≤ R → 1 ≤ t → ‖w.1‖ ≤ 5 / 4 →
      solder R t w = DiskBundle.ambient .old w := by
  intro R t w hR ht hw
  rw [solder, profile_end hR ht hw]
  rfl

public theorem profile_freeze :
    ∀ (R : ℝ) {t : ℝ}, 1 ≤ t → profile R t = profile R 1 := by
  intro R t ht
  funext r
  obtain ⟨h₁, h₂, h₃⟩ := phases_one ht
  obtain ⟨k₁, k₂, k₃⟩ := phases_one (t := 1) le_rfl
  simp only [profile_def, Profiles.frame, blend, axial, torusScale, h₁, h₂, h₃, k₁, k₂, k₃]

public theorem solder_freeze :
    ∀ (R : ℝ) {t : ℝ}, 1 ≤ t → solder R t = solder R 1 := by
  intro R t ht
  funext w
  simp only [solder, profile_freeze R ht]

public theorem profile_center :
    ∀ {R : ℝ} (t : ℝ) {r : ℝ}, 1 ≤ R → r ≤ 1 / 100 →
      (profile R t r).mer = 2 * π * r ∧
      (profile R t r).vol = 1 ∧
      (profile R t r).frame = (profile R t 0).frame := by
  intro R t r hR hr
  simp only [profile_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [old.small hr]; ring
  · simp [axial, bump_inner (show r ≤ 2 by linarith)]
  · rw [Profiles.frame, Profiles.frame, blend_inner (by linarith), blend_inner (by norm_num),
      torusScale_inner hR (by linarith), torusScale_inner hR (by norm_num)]

public theorem le_volume :
    ∀ R t r : ℝ, 1 ≤ (profile R t r).vol := by
  intro R t r
  rw [profile_def]
  exact (axial_mem R t r).1

public theorem volume_le :
    ∀ R t r : ℝ, (profile R t r).vol ≤ 1 + exp (0.75 * R) := by
  intro R t r
  rw [profile_def]
  exact (axial_mem R t r).2

public theorem mer_pos :
    ∀ (R t : ℝ) {r : ℝ}, 0 < r → 0 < (profile R t r).mer := by
  intro R t r hr
  have h := old.pos hr
  simp only [profile_def]
  rcases (blend_mem t r).1.eq_or_lt with h₀ | h₀
  · rw [← h₀, sub_zero, one_mul, zero_mul, add_zero]
    positivity
  · have : 0 ≤ 1 - blend t r := sub_nonneg.mpr (blend_mem ..).2
    positivity

private theorem cigar_bounds :
    ∃ C : ℝ, 2 * π ≤ C ∧ ∀ r ∈ Icc (0 : ℝ) 10,
      r ≤ C * DiskBundle.profile .old r ∧ DiskBundle.profile .old r ≤ C * r := by
  let k := Icc (1 / 100 : ℝ) 10
  have hpos : ∀ r ∈ k, 0 < r := fun _ hr ↦ lt_of_lt_of_le (by norm_num) hr.1
  have hc := old.smooth.continuous
  have h₁ : ContinuousOn (fun r ↦ r / DiskBundle.profile .old r) k :=
    continuousOn_id.div hc.continuousOn (fun _ hr ↦ (old.pos (hpos _ hr)).ne')
  have h₂ : ContinuousOn (fun r ↦ DiskBundle.profile .old r / r) k :=
    hc.continuousOn.div continuousOn_id (fun _ hr ↦ (hpos _ hr).ne')
  obtain ⟨a, ha⟩ := (isCompact_Icc.image_of_continuousOn h₁).bddAbove
  obtain ⟨b, hb⟩ := (isCompact_Icc.image_of_continuousOn h₂).bddAbove
  let C := max (2 * π) (max a b)
  have hc : 2 * π ≤ C := le_max_left ..
  refine ⟨C, hc, ?_⟩
  intro r hr
  rcases le_total r (1 / 100) with h | h
  · rw [old.small h]
    have hp : 1 ≤ 2 * π := by linarith [two_le_pi]
    refine ⟨?_, mul_le_mul_of_nonneg_right hc hr.1⟩
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hr.1 (one_le_mul_of_one_le_of_one_le (hp.trans hc) hp)
  · have hk : r ∈ k := ⟨h, hr.2⟩
    exact ⟨(div_le_iff₀ (old.pos (hpos _ hk))).mp
        ((ha (mem_image_of_mem _ hk)).trans ((le_max_left ..).trans (le_max_right ..))),
      (div_le_iff₀ (hpos _ hk)).mp
        ((hb (mem_image_of_mem _ hk)).trans ((le_max_right ..).trans (le_max_right ..)))⟩

public theorem mer_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ R t, ∀ r ∈ Icc (0 : ℝ) 10,
      r ≤ C * (profile R t r).mer ∧ (profile R t r).mer ≤ C * r := by
  obtain ⟨C, hp, hC⟩ := cigar_bounds
  have hp1 : 1 ≤ 2 * π := by linarith [two_le_pi]
  refine ⟨C, one_pos.trans_le (hp1.trans hp), ?_⟩
  intro R t r hr
  obtain ⟨h₁, h₂⟩ := hC r hr
  have hlo : r ≤ C * (2 * π * r) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hr.1 (one_le_mul_of_one_le_of_one_le (hp1.trans hp) hp1)
  have hhi : 2 * π * r ≤ C * r := mul_le_mul_of_nonneg_right hp hr.1
  have hs := (blend_mem t r).1
  have hs' := sub_nonneg.mpr (blend_mem t r).2
  simp only [profile_def]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hlo hs', mul_le_mul_of_nonneg_left h₁ hs]
  · linarith only [mul_le_mul_of_nonneg_left hhi hs', mul_le_mul_of_nonneg_left h₂ hs]

public theorem det_pos :
    ∀ R t r : ℝ, 0 < (profile R t r).frame.det := by
  simp only [profile_def]
  exact Profiles.frame_det_pos

public theorem frame_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ R t r : ℝ,
      ‖(profile R t r).frame‖ ^ 2 ≤ C * (profile R t r).frame.det := by
  simp only [profile_def]
  exact Profiles.frame_bounds

public theorem frame_compact :
    ∃ K : Set ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)), IsCompact K ∧ (∀ m ∈ K, 0 < m.det) ∧
      ∀ R, 1 ≤ R → ∀ t r : ℝ,
        ∃ k ∈ Icc (exp (-R)) 1, ∃ m ∈ K, (profile R t r).frame = k • m := by
  simp only [profile_def]
  exact Profiles.frame_compact

public theorem mer_smooth :
    ∀ R : ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (profile R p.1 p.2).mer) := by
  intro R
  simp only [profile_def]
  exact ((contDiff_const.sub blend_smooth).mul (contDiff_const.mul contDiff_snd)).add
    (blend_smooth.mul (old.smooth.comp contDiff_snd))

public theorem volume_smooth :
    ∀ R : ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (profile R p.1 p.2).vol) := by
  simp only [profile_def]
  exact axial_smooth

public theorem frame_smooth :
    ∀ R : ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (profile R p.1 p.2).frame) := by
  simp only [profile_def]
  exact Profiles.frame_smooth

end Yamabe.Surgery.Drilling.Taper

end OAI
