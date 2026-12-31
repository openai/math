module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Front

/-!
# Variance inequalities for profiles

Integral bookkeeping; `second` is definitionally `potential` of
`Flow` when applied to the kappa of an activation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open MeasureTheory (volume)
open intervalIntegral Filter
open scoped Topology

/-- Integrated upper tail beyond a strike. -/
def strike (r : ℝ) (κ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi t, r - κ u

/-- Half the uncentered second moment. -/
def second (r : ℝ) (κ : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), strike r κ t

private theorem truncate {g : ℝ → ℝ} {s t : ℝ}
    (hst : s ≤ t) (hv : ∀ u, t < u → g u = 0) :
    (∫ u in Set.Ioi s, g u) = ∫ u in s..t, g u := by
  rw [integral_of_le hst]
  apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    measurableSet_Ioi Set.Ioc_subset_Ioi_self
  intro x hx
  apply hv
  exact lt_of_not_ge (fun h => hx.2 ⟨hx.1, h⟩)

namespace Front

variable {r c ν : ℝ} {κ : ℝ → ℝ}
variable (h : Front r c ν κ)

include h

theorem strike_eq (t : ℝ) :
    strike r κ t = fluence κ t - r*t + ν := by
  obtain ⟨s, hs⟩ := exists_gt (max t c)
  rw [max_lt_iff] at hs
  have hv : ∀ u, s < u → r - κ u = 0 := fun u hu => by
    rw [h.late_rank (hs.2.trans hu), sub_self]
  rw [strike, truncate hs.1.le hv,
    integral_sub intervalIntegrable_const h.mono.intervalIntegrable,
    integral_const, smul_eq_mul, ← h.fluence_sub, h.late hs.2.le]
  ring

theorem strike_late {t : ℝ} (ht : c ≤ t) : strike r κ t = 0 := by
  rw [h.strike_eq, h.late ht]
  ring

theorem strike_anti : Antitone (strike r κ) := by
  intro s t hst
  rw [h.strike_eq, h.strike_eq]
  linarith only [h.secant_right hst,
    mul_le_mul_of_nonneg_left (h.rank_le t) (sub_nonneg.mpr hst)]

theorem strike_nonneg (t : ℝ) : 0 ≤ strike r κ t :=
  MeasureTheory.integral_nonneg (fun u => sub_nonneg.mpr (h.rank_le u))

theorem second_nonneg : 0 ≤ second r κ :=
  MeasureTheory.integral_nonneg h.strike_nonneg

theorem second_eq {b : ℝ} (hb : c ≤ b) :
    second r κ = ∫ t in (0:ℝ)..b, strike r κ t :=
  truncate (h.nonneg.trans hb) (fun _ ht => h.strike_late (hb.trans ht.le))

theorem integral_strike_neg {a : ℝ} (ha : a ≤ 0) :
    (∫ t in a..0, strike r κ t) = -a * ν + r * a^2 / 2 := by
  let g t := strike r κ (a-t)
  have hg : Monotone g :=
    fun _ _ hxy => h.strike_anti (sub_le_sub le_rfl hxy)
  have e : (∫ t in a..0, strike r κ t + g t) = ∫ _t in a..0, 2*ν-r*a := by
    apply integral_congr
    rw [Set.uIcc_of_le ha]
    intro t ht
    dsimp only
    rw [h.strike_eq, h.fluence_early ht.2]
    unfold g
    rw [h.strike_eq, h.fluence_early (sub_nonpos.mpr ht.1)]
    ring
  rw [integral_add h.strike_anti.intervalIntegrable hg.intervalIntegrable,
    integral_const, smul_eq_mul] at e
  unfold g at e
  rw [integral_comp_sub_left, sub_zero, sub_self] at e
  linarith only [e]

theorem integral_strike {a b : ℝ} (ha : a ≤ 0) (hb : c ≤ b) :
    (∫ t in a..b, strike r κ t) =
      -a * ν + r * a^2 / 2 + second r κ := by
  rw [← h.integral_strike_neg ha, h.second_eq hb]
  exact (integral_add_adjacent_intervals h.strike_anti.intervalIntegrable
    h.strike_anti.intervalIntegrable).symm

theorem second_lower {a b : ℝ} {g : ℝ → ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hi : IntervalIntegrable g volume a b)
    (hg : ∀ t, g t ≤ strike r κ t) :
    (∫ t in a..b, g t) + a * ν - r * a^2 / 2 ≤ second r κ := by
  have l := integral_mono (ha.trans hb) hi h.strike_anti.intervalIntegrable hg
  obtain ⟨d, hd⟩ := exists_gt (max b c)
  rw [max_lt_iff] at hd
  have e := h.integral_strike ha hd.2.le
  rw [← integral_add_adjacent_intervals (b := b)
    h.strike_anti.intervalIntegrable h.strike_anti.intervalIntegrable] at e
  have n : 0 ≤ ∫ t in b..d, strike r κ t :=
    integral_nonneg hd.1.le fun t _ => h.strike_nonneg t
  linarith only [e, l, n]

/-- Upper bound by comparison with a translate. Think shifting the
drive by a whole payload of moment d; we want to know how much
variance can be gained by adding a partial payload. -/
theorem second_upper {d c' ν' : ℝ} {κ' g : ℝ → ℝ}
    (h' : Front r c' ν' κ') (hd : 0 ≤ d)
    (hg : Antitone g) (hv : ∀ t, c < t → g t = 0)
    (hle : ∀ t, 0 ≤ t → strike r κ' t ≤
      strike r κ (t-d) - d * (r - κ t) + g t) :
    second r κ' ≤ second r κ + (∫ t in (0:ℝ)..c, g t) + r * d^2 / 2 := by
  obtain ⟨b, hb⟩ := exists_gt (max (c+d) c')
  rw [max_lt_iff] at hb
  have hbc : c ≤ b := (le_add_of_nonneg_right hd).trans hb.1.le
  have he : (∫ t in (0:ℝ)..b, g t) = ∫ t in (0:ℝ)..c, g t :=
    Eq.trans (truncate (h.nonneg.trans hbc) (fun t ht => hv t (hbc.trans_lt ht))).symm
      (truncate h.nonneg hv)
  have hm : (∫ t in (0:ℝ)..b, r - κ t) = ν := by
    rw [integral_sub intervalIntegrable_const h.mono.intervalIntegrable,
      integral_const, smul_eq_mul]
    change _ - fluence κ b = ν
    rw [h.late hbc]
    ring
  have hanti : Antitone (fun t => strike r κ (t-d)) :=
    fun _ _ ht => h.strike_anti (sub_le_sub ht le_rfl)
  have hi : IntervalIntegrable (fun t => d * (r - κ t)) volume 0 b :=
    (intervalIntegrable_const.sub h.mono.intervalIntegrable).const_mul d
  rw [h'.second_eq hb.2.le]
  calc
    _ ≤ ∫ t in (0:ℝ)..b, strike r κ (t-d) - d * (r - κ t) + g t :=
      integral_mono_on (h.nonneg.trans hbc)
        h'.strike_anti.intervalIntegrable
        ((hanti.intervalIntegrable.sub hi).add hg.intervalIntegrable)
        (fun t ht => hle t ht.1)
    _ = _ := by
      rw [integral_add _ hg.intervalIntegrable, he,
        integral_sub hanti.intervalIntegrable hi, integral_const_mul, hm,
        integral_comp_sub_right, zero_sub,
        h.integral_strike (neg_nonpos.mpr hd) (le_sub_iff_add_le.mpr hb.1.le)]
      · ring
      · exact hanti.intervalIntegrable.sub hi

end Front
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
