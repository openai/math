module

public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Profiles cover signals given up to ae

Bridge to inputs measurable for the completed measure, and Jordan inputs
specified by a representative continuous almost everywhere.
-/

public section
namespace OAI.NumberTheory.Langlands.Profile

open Analysis.Langlands

open TimeGroup Set Function Filter _root_.MeasureTheory
open scoped Topology

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
  {f : TimeGroup G → ℝ} {K : Set (TimeGroup G)} {M : ℝ}

/-- All ae classes of bounded nonnegative signals of compact support
have Borel representatives, i.e., profiles. -/
lemma of_aemeasurable [T2Space G] (hK : IsCompact K) (hM : 0 ≤ M)
    (hf : AEMeasurable f (kappa G))
    (hb : ∀ᵐ x ∂(kappa G), f x ∈ Icc 0 M ∧ (x ∉ K → f x = 0)) :
    ∃ p : Profile G, p =ᵐ[kappa G] f ∧ support p ⊆ K ∧ ∀ x, p x ≤ M := by
  let g := K.indicator fun x => min (max (hf.mk f x) 0) M
  have gn : 0 ≤ g := indicator_nonneg (fun _ _ => le_min (le_max_right ..) hM)
  have gm x : g x ≤ M := by
    by_cases h : x ∈ K <;> simp [g, h, hM]
  have gs : support g ⊆ K := support_indicator_subset ..
  have gi : IsSignal g :=
    ⟨((hf.measurable_mk.max measurable_const).min measurable_const).indicator
        hK.measurableSet,
      .of_support_subset_isCompact hK gs, M, fun x => by
        rw [Real.norm_of_nonneg (gn x)]
        exact gm x⟩
  refine ⟨⟨g, gi, gn⟩, ?_, gs, gm⟩
  filter_upwards [hb, hf.ae_eq_mk] with x hx e
  by_cases h : x ∈ K
  · simp [g, h, ← e, hx.1.1, hx.1.2]
  · simp [g, h, hx.2 h]

/-- For Jordan signals (bounded nonnegative, compact support, continuous
ae; no a priori Borel hypothesis), there is a lower semicontinuous
representative which is a Jordan profile, given by neighborhood liminf. -/
lemma of_jordan (hf : HasCompactSupport f)
    (hn : 0 ≤ f) (hm : ∀ x, f x ≤ M) (hj : ∀ᵐ x ∂(kappa G), ContinuousAt f x) :
    ∃ p : Profile G, p.Jordan ∧ p =ᵐ[kappa G] f ∧ p.toFun ≤ f ∧
      LowerSemicontinuous p ∧ ∀ x, p x = liminf f (𝓝 x) := by
  have ub (x) : (𝓝 x).IsCoboundedUnder (· ≥ ·) f :=
    IsBoundedUnder.isCoboundedUnder_ge ⟨M, eventually_map.mpr (Eventually.of_forall hm)⟩
  have lb (x) : (𝓝 x).IsBoundedUnder (· ≥ ·) f :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hn)⟩
  let g x := liminf f (𝓝 x)
  have gn : 0 ≤ g := fun x => le_liminf_of_le (ub x) (Eventually.of_forall hn)
  have gf : g ≤ f := fun x => liminf_le_of_frequently_le
    (frequently_nhds_iff.mpr fun _ hx _ => ⟨x, hx, le_rfl⟩) (lb x)
  have gl : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff]
    refine fun x => lowerSemicontinuousAt_iff.mpr fun a ha => ?_
    obtain ⟨b, hb, hb'⟩ := exists_between ha
    filter_upwards [(eventually_lt_of_lt_liminf hb' (lb x)).eventually_nhds] with y hy
    exact hb.trans_le (le_liminf_of_le (ub y) (hy.mono fun _ h => h.le))
  have gi : IsSignal g :=
    ⟨gl.measurable, hf.mono (fun x hx h =>
      hx (le_antisymm ((gf x).trans (le_of_eq h)) (gn x))),
      M, fun x => by
        rw [Real.norm_of_nonneg (gn x)]
        exact (gf x).trans (hm x)⟩
  refine ⟨⟨g, gi, gn⟩, ?_, hj.mono (fun _ h => h.tendsto.liminf_eq), gf, gl, fun _ => rfl⟩
  refine hj.mono fun x hx => tendsto_order.mpr
    ⟨lowerSemicontinuousAt_iff.mp (gl x), fun b hb => ?_⟩
  have hb' : f x < b := hx.tendsto.liminf_eq ▸ hb
  exact (hx.eventually (gt_mem_nhds hb')).mono fun y h => (gf y).trans_lt h

end OAI.NumberTheory.Langlands.Profile
