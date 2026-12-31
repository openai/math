module

public import OAI.NumberTheory.Langlands.Profile.Basic
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory

/-!
# Lower semicontinuous majorants
-/

public section

namespace OAI.NumberTheory.Langlands.Profile

open Analysis.Langlands

open _root_.MeasureTheory Filter Function TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]

/-- Approximate a profile pointwise from above in mass by
lower semicontinuous profiles. -/
theorem exists_upper_lsc (p : Profile G) {ε : ℝ} (he : 0 < ε) :
    ∃ q : Profile G, p ≤ q ∧ q.mass < p.mass + ε ∧ LowerSemicontinuous q := by
  obtain ⟨g, hg, lg, ig, vg, mg⟩ := exists_lt_lowerSemicontinuous_integral_lt p p.integrable he
  obtain ⟨K, hK, hk⟩ := exists_compact_superset p.hasCompactSupport
  obtain ⟨c, hc⟩ := p.bdd
  let b := Profile.strip isOpen_interior.measurableSet
    (hK.closure_of_subset interior_subset) c.toNNReal
  have lb : LowerSemicontinuous b :=
    isOpen_interior.lowerSemicontinuous_indicator (by positivity)
  have hb : p ≤ b := by
    intro x
    by_cases hx : p x = 0
    · simp [hx]
    change _ ≤ (interior K).indicator (fun _ => (c.toNNReal : ℝ)) x
    rw [Set.indicator_of_mem (hk (subset_tsupport _ hx)), ← p.norm_apply]
    exact (hc x).trans (Real.le_coe_toNNReal c)
  let q := fun x => (min (b x : EReal) (g x)).toReal
  have lt (x) : ⊥ < g x := (EReal.bot_lt_coe _).trans (hg x)
  have eq (x) : (q x : EReal) = min (b x : EReal) (g x) :=
    EReal.coe_toReal ((min_le_left ..).trans_lt (EReal.coe_lt_top _)).ne
      (lt_min (EReal.bot_lt_coe _) (lt x)).ne'
  have hq (x) : p x ≤ q x := by
    rw [← EReal.coe_le_coe_iff, eq]
    exact le_min (EReal.coe_le_coe (hb x)) (hg x).le
  have lq : LowerSemicontinuous q := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro t
    have ht : q ⁻¹' Set.Ioi t = (b.toFun ⁻¹' Set.Ioi t) ∩ (g ⁻¹' Set.Ioi (t : EReal)) := by
      ext x
      change t < q x ↔ t < b x ∧ (t : EReal) < g x
      rw [← EReal.coe_lt_coe_iff, eq, lt_min_iff, EReal.coe_lt_coe_iff]
    rw [ht]
    exact (lb.isOpen_preimage _).inter (lg.isOpen_preimage _)
  have nn (x) : 0 ≤ q x := (p.nonneg x).trans (hq x)
  have sq : IsSignal q := b.isSignal.of_norm_le_norm lq.measurable (fun x => by
    rw [Real.norm_of_nonneg (nn x), b.norm_apply, ← EReal.coe_le_coe_iff, eq]
    exact min_le_left ..)
  let Q : Profile G := ⟨q, sq, nn⟩
  refine ⟨Q, hq, (integral_mono_ae Q.integrable ig ?_).trans_lt mg, lq⟩
  filter_upwards [vg] with x hx
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hx.ne (lt x).ne']
  exact (eq x).trans_le (min_le_right ..)

end OAI.NumberTheory.Langlands.Profile
