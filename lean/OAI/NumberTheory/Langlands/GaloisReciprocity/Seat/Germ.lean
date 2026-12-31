module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Capacity germ at broad widths

Numeric lemmas for the convergence step in the pure response construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open MeasureTheory Filter
open scoped Topology

/-- Fekete-type growth lemma with real widths and minimum width. -/
lemma broad_limit {g : ℝ → ℝ} {W r : ℝ} (hW : 0 ≤ W)
    (h₀ : ∀ v, W < v → 0 ≤ g v) (hr : ∀ v, W < v → g v ≤ v*r)
    (hadd : ∀ u v, W < u → W < v → g u + g v ≤ g (u+v)) :
    ∃ c, (∀ v, W < v → g v ≤ v*c) ∧
      Tendsto (fun w => g w / w) atTop (𝓝 c) := by
  let A := (fun w => g w / w) '' Set.Ioi W
  have hb : BddAbove A := by
    refine ⟨r, ?_⟩
    rintro _ ⟨w, hw : W < w, rfl⟩
    exact (div_le_iff₀' (hW.trans_lt hw)).mpr (hr w hw)
  have hsup {v} (hv : W < v) : g v / v ≤ sSup A :=
    le_csSup hb ⟨v, hv, rfl⟩
  refine ⟨_, fun v hv => (div_le_iff₀' (hW.trans_lt hv)).mp (hsup hv),
    tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro x hx
    have hne : A.Nonempty := (Set.nonempty_Ioi).image _
    obtain ⟨_, ⟨v, hv : W < v, rfl⟩, hvx⟩ := exists_lt_of_lt_csSup hne hx
    have hv0 := hW.trans_lt hv
    let y := g v / v
    have ey : v * y = g v := mul_div_cancel₀ _ hv0.ne'
    have hy : 0 ≤ y := div_nonneg (h₀ v hv) hv0.le
    have hlow (w : ℝ) (hw : W < w) : w*y - 2*g v ≤ g w := by
      obtain ⟨n, hn⟩ := exists_nat_gt (w/v)
      rw [div_lt_iff₀ hv0] at hn
      induction n generalizing w with
      | zero => simp only [Nat.cast_zero, zero_mul] at hn; linarith
      | succ n ih =>
        by_cases h : w ≤ 2*v
        · linarith only [mul_le_mul_of_nonneg_right h hy, ey, h₀ w hw]
        have hu : W < w - v := by linarith
        have step := hadd (w-v) v hu hv
        rw [sub_add_cancel] at step
        rw [Nat.cast_succ] at hn
        linarith only [step, ey, ih (w-v) hu (by linarith)]
    change x < y at hvx
    filter_upwards [eventually_gt_atTop W,
      eventually_gt_atTop (2*g v / (y-x))] with w hw hd
    apply (lt_div_iff₀ (hW.trans_lt hw)).mpr
    linarith only [(div_lt_iff₀ (sub_pos.mpr hvx)).mp hd, hlow w hw]
  · intro x hx
    filter_upwards [eventually_gt_atTop W] with w hw
    exact (hsup hw).trans_lt hx

/-- Primitive of a rank profile. -/
def fluence (κ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, κ s

/-- Germ of capacity as widths grow. We'll show `κ` is the actual
limit of normalized ranks, so `fluence κ` is the limit
of normalized capacities. -/
structure CapGerm (W r : ℝ) (k f : ℝ → ℝ → ℝ) (κ : ℝ → ℝ) : Prop where
  mass : 0 ≤ W
  mono {w} : W < w → Monotone (k w)
  left {w} : W < w → ∀ t, Tendsto (k w) (𝓝[<] t) (𝓝 (k w t))
  origin {w t} : W < w → t ≤ 0 → k w t = 0
  nonneg {w} : W < w → ∀ t, 0 ≤ k w t
  bounded {w} : W < w → ∀ t, k w t ≤ w*r
  capacity {w} : W < w → ∀ t, f w t = ∫ s in (0:ℝ)..t, k w s
  superadd {u v} : W < u → W < v → ∀ t, k u t + k v t ≤ k (u+v) t
  profile (t) : κ t = limUnder atTop (fun w => k w t / w)

namespace CapGerm

variable {W r : ℝ} {k f : ℝ → ℝ → ℝ} {κ : ℝ → ℝ}
variable (h : CapGerm W r k f κ)

include h

private theorem both (t : ℝ) :
    (∀ w, W < w → k w t ≤ w * κ t) ∧
      Tendsto (fun w => k w t / w) atTop (𝓝 (κ t)) := by
  obtain ⟨c, hc, hl⟩ := broad_limit (g := fun w => k w t) h.mass
    (fun _ hw => h.nonneg hw t) (fun _ hw => h.bounded hw t)
    (fun _ _ hu hv => h.superadd hu hv t)
  rw [h.profile, hl.limUnder_eq]
  exact ⟨hc, hl⟩

theorem tendsto_rank (t : ℝ) :
    Tendsto (fun w => k w t / w) atTop (𝓝 (κ t)) :=
  (h.both t).2

theorem rank_le {w} (hw : W < w) (t : ℝ) : k w t ≤ w * κ t :=
  (h.both t).1 w hw

theorem mono_profile : Monotone κ := by
  intro s t hst
  apply le_of_tendsto_of_tendsto (h.tendsto_rank _) (h.tendsto_rank _)
  filter_upwards [eventually_gt_atTop W] with w hw
  exact div_le_div_of_nonneg_right (h.mono hw hst) (h.mass.trans hw.le)

theorem profile_origin {t} (ht : t ≤ 0) : κ t = 0 := by
  apply tendsto_nhds_unique_of_eventuallyEq (h.tendsto_rank _) tendsto_const_nhds
  filter_upwards [eventually_gt_atTop W] with w hw
  simp only [h.origin hw ht, zero_div]

theorem profile_left (t : ℝ) : Tendsto κ (𝓝[<] t) (𝓝 (κ t)) := by
  rw [tendsto_order]
  constructor
  · intro y hy
    obtain ⟨w, hw, hyw⟩ := ((eventually_gt_atTop W).and
      ((h.tendsto_rank t).eventually (lt_mem_nhds hy))).exists
    have hl := (h.left hw t).div_const w
    filter_upwards [hl.eventually (lt_mem_nhds hyw)] with s hs
    exact hs.trans_le ((div_le_iff₀' (h.mass.trans_lt hw)).mpr (h.rank_le hw _))
  · intro y hy
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h.mono_profile (le_of_lt hs)).trans_lt hy

theorem tendsto_cap (t : ℝ) :
    Tendsto (fun w => f w t / w) atTop (𝓝 (fluence κ t)) := by
  have hl : Tendsto (fun w => ∫ s in (0:ℝ)..t, k w s / w) atTop (𝓝 (fluence κ t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => r)
    · filter_upwards [eventually_gt_atTop W] with w hw
      exact ((h.mono hw).measurable.div_const w).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop W] with w hw
      refine .of_forall fun s _ => ?_
      rw [Real.norm_of_nonneg (div_nonneg (h.nonneg hw s) (h.mass.trans hw.le))]
      exact (div_le_iff₀' (h.mass.trans_lt hw)).mpr (h.bounded hw _)
    · exact intervalIntegrable_const
    · exact .of_forall fun s _ => h.tendsto_rank s
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop W] with w hw
  rw [h.capacity hw, intervalIntegral.integral_div]

open intervalIntegral

theorem integral_error {w} (hw : W < w) (t : ℝ) :
    (∫ s in (0:ℝ)..t, w * κ s - k w s) = w * fluence κ t - f w t := by
  rw [h.capacity hw,
    integral_sub (h.mono_profile.intervalIntegrable.const_mul w) (h.mono hw).intervalIntegrable,
    intervalIntegral.integral_const_mul, fluence]

theorem error_mono {w} (hw : W < w) :
    Monotone (fun t => w * fluence κ t - f w t) := by
  intro s t hst
  have hi {a b} : IntervalIntegrable (fun u => w * κ u - k w u) volume a b :=
    (h.mono_profile.intervalIntegrable.const_mul w).sub (h.mono hw).intervalIntegrable
  dsimp only
  rw [← h.integral_error hw, ← h.integral_error hw, ← sub_nonneg,
    integral_interval_sub_left hi hi]
  exact integral_nonneg hst fun u _ => sub_nonneg.mpr (h.rank_le hw u)

theorem cap_le {w} (hw : W < w) {t} (ht : 0 ≤ t) :
    f w t ≤ w * fluence κ t := by
  rw [← sub_nonneg, ← h.integral_error hw]
  exact integral_nonneg ht fun u _ => sub_nonneg.mpr (h.rank_le hw u)

end CapGerm
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
