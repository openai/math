module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Germ

/-!
# An asymptotic rank profile of bounded support
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open MeasureTheory (volume)
open intervalIntegral Filter
open scoped Topology

/-- Left-continuous cumulative (strict) mass function.
Support in [0,c], total mass r and mean ν, both encoded by
the asymptote of the primitive. -/
structure Front (r c ν : ℝ) (κ : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ c
  mono : Monotone κ
  left (t : ℝ) : Tendsto κ (𝓝[<] t) (𝓝 (κ t))
  origin {t} : t ≤ 0 → κ t = 0
  late {t} : c ≤ t → fluence κ t = r * t - ν

/-- Obtain a front by bounding the capacity's deviation
at late times as widths grow. -/
theorem CapGerm.front
    {W r : ℝ} {k f : ℝ → ℝ → ℝ} {κ : ℝ → ℝ}
    (h : CapGerm W r k f κ) {c ν : ℝ}
    (hc : 0 ≤ c)
    (hb : ∀ t, c ≤ t → ∃ M, ∀ᶠ w in atTop, |f w t - w * (r*t - ν)| ≤ M) :
    Front r c ν κ := by
  refine ⟨hc, h.mono_profile, h.profile_left, h.profile_origin, fun {t} ht => ?_⟩
  obtain ⟨M, hM⟩ := hb t ht
  have hl : Tendsto (fun w : ℝ => M/w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [← sub_eq_zero, ← abs_nonpos_iff]
  apply le_of_tendsto_of_tendsto ((h.tendsto_cap t).sub_const _).abs hl
  filter_upwards [eventually_gt_atTop 0, hM] with w hw hd
  apply (le_div_iff₀' hw).mpr
  rwa [← abs_of_pos hw, ← abs_mul, abs_of_pos hw,
    mul_sub, mul_div_cancel₀ _ hw.ne']

namespace Front

variable {r c ν : ℝ} {κ : ℝ → ℝ}
variable (h : Front r c ν κ)

include h

theorem rank_nonneg (t : ℝ) : 0 ≤ κ t := by
  rcases le_total t 0 with ht|ht
  · exact (h.origin ht).ge
  · exact (h.origin le_rfl).ge.trans (h.mono ht)

theorem fluence_early {t} (ht : t ≤ 0) : fluence κ t = 0 := by
  rw [fluence, integral_symm]
  have hc := integral_congr (a := t) (b := 0) (μ := volume)
    (f := κ) (g := fun _ => 0) (by
      rw [Set.uIcc_of_le ht]
      exact fun x hx => h.origin hx.2)
  rw [hc, integral_zero, neg_zero]

theorem fluence_sub (s t : ℝ) :
    fluence κ t - fluence κ s = ∫ x in s..t, κ x :=
  integral_interval_sub_left h.mono.intervalIntegrable h.mono.intervalIntegrable

theorem secant_left {s t} (hst : s ≤ t) :
    (t-s)*κ s ≤ fluence κ t - fluence κ s := by
  rw [h.fluence_sub, ← smul_eq_mul, ← integral_const]
  exact integral_mono_on hst intervalIntegrable_const h.mono.intervalIntegrable
    (fun _ hx => h.mono hx.1)
theorem secant_right {s t} (hst : s ≤ t) :
    fluence κ t - fluence κ s ≤ (t-s)*κ t := by
  rw [h.fluence_sub, ← smul_eq_mul, ← integral_const]
  exact integral_mono_on hst h.mono.intervalIntegrable intervalIntegrable_const
    (fun _ hx => h.mono hx.2)

theorem late_rank {t} (ht : c < t) : κ t = r := by
  have hs := h.secant_left (show t ≤ t+1 by linarith)
  rw [h.late (by linarith), h.late ht.le] at hs
  apply le_antisymm
  · linarith only [hs]
  · have hl := h.secant_right ht.le
    rw [h.late ht.le, h.late le_rfl] at hl
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
    linarith only [hl]

theorem rank_le (t : ℝ) : κ t ≤ r := by
  obtain ⟨s, hs⟩ := exists_gt (max t c)
  rw [max_lt_iff] at hs
  exact (h.mono hs.1.le).trans_eq (h.late_rank hs.2)

theorem mean : (∫ t in (0:ℝ)..c, r - κ t) = ν := by
  rw [integral_sub intervalIntegrable_const h.mono.intervalIntegrable,
    integral_const, smul_eq_mul]
  change _ - fluence κ c = ν
  rw [h.late le_rfl]
  ring
variable {d c' ν' : ℝ} {κ' : ℝ → ℝ}

/-- If the profile shifted by d is below the second profile, and
the means satisfy the opposite restriction, then we have exact shift. -/
theorem shift (h' : Front r c' ν' κ')
    (hle : ∀ t, κ t ≤ κ' (t + d))
    (hm : ν + r*d ≤ ν') (t : ℝ) :
    κ' (t+d) = κ t ∧ fluence κ' (t+d) = fluence κ t := by
  have hd : Monotone (fun s => fluence κ' (s+d) - fluence κ s) := by
    intro x y hxy
    dsimp only
    suffices fluence κ y - fluence κ x ≤ fluence κ' (y+d) - fluence κ' (x+d) by
      linarith only [this]
    rw [h.fluence_sub, h'.fluence_sub, ← integral_comp_add_right]
    have mono' : Monotone (fun s => κ' (s+d)) :=
      fun _ _ hs => h'.mono (add_le_add_left hs d)
    exact integral_mono hxy h.mono.intervalIntegrable mono'.intervalIntegrable hle
  have e (x : ℝ) : fluence κ' (x+d) = fluence κ x := by
    obtain ⟨a, ha⟩ := exists_lt (min x (min 0 (-d)))
    obtain ⟨b, hb⟩ := exists_gt (max x (max c (c'-d)))
    rw [lt_min_iff, lt_min_iff] at ha
    rw [max_lt_iff, max_lt_iff] at hb
    have l := hd ha.1.le
    have u := hd hb.1.le
    dsimp only at l u
    rw [h.fluence_early ha.2.1.le, h'.fluence_early (by linarith)] at l
    rw [h.late hb.2.1.le, h'.late (sub_le_iff_le_add.mp hb.2.2.le)] at u
    linarith only [l, u, hm]
  refine ⟨le_antisymm ?_ (hle t), e t⟩
  apply le_of_tendsto (h'.left _)
  filter_upwards [self_mem_nhdsWithin] with x hx
  change x < t+d at hx
  have l := h'.secant_left hx.le
  rw [e, ← sub_add_cancel x d, e, sub_add_cancel] at l
  have u := h.secant_right ((sub_lt_iff_lt_add).mpr hx).le
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hx)
  linarith only [l, u]

end Front
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
