module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public import OAI.NumberTheory.Langlands.LocalRecipe.Reader.Read
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.MonotoneContinuity

/-! # Reflected integral limit -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LocalRecipe.Reader
open Filter MeasureTheory Depths
open scoped Topology

noncomputable section
universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)] {R : LocalRecipe U C}
variable [Serre.Available.{max u v}]
variable (A : R.Reader) (X Y : R.cat)

abbrev Space (C : I → Ac.{v}) [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LocalCore (C i)] :=
  Σ i, Eval (C i)

def slope (j : Space C) (t : ℝ) :=
  (evlen j.2).profile (X.rep j.1) (R.depth j.1 t)

def slopeSec (q r : ℚ) (j : Space C) :=
  (evlen j.2).sec (X.rep j.1) (R.depth j.1 q) (R.depth j.1 r)

def mesh : Filter (Space C) :=
  ⨅ q, ⨅ r, comap (slopeSec X q r) (𝓝 (A.length.sec X q r))

instance : (mesh A X).IsCountablyGenerated := by unfold mesh; infer_instance

theorem le_mesh : A.v.f ≤ mesh A X :=
  le_iInf₂ fun _ _ => map_le_iff_le_comap.mp (A.tendsto_sec X _ _)

theorem sec_mesh (q r : ℚ) :
    Tendsto (slopeSec X q r) (mesh A X) (𝓝 (A.length.sec X q r)) := by
  apply map_le_iff_le_comap.mpr
  unfold mesh
  refine iInf_le_of_le q ?_
  exact iInf_le _ r


theorem anti_slope (j : Space C) : Antitone (slope X j) :=
  fun _ _ h => (evlen _).profile_anti _ (R.depth_mono _ h)

theorem slope_mesh {t : ℝ} (ht : 0 < t) (hc : ContinuousAt (A.length.profile X) t) :
    Tendsto (fun j => slope X j t) (mesh A X) (𝓝 (A.length.profile X t)) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    obtain ⟨l,u,⟨hl,hu⟩,H⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hc.tendsto.eventually (lt_mem_nhds hb))
    obtain ⟨q,hq,hqu⟩ := exists_rat_btwn hu
    obtain ⟨r,hr,hru⟩ := exists_rat_btwn hqu
    have q0 := (ht.trans hq).le
    have b' := lt_of_lt_of_le (H ⟨hl.trans (hq.trans hr),hru⟩)
      (A.length.profile_le_sec X q0 hr)
    filter_upwards [(A.sec_mesh X q r).eventually (lt_mem_nhds b')] with j bj
    exact lt_of_lt_of_le (lt_of_lt_of_le bj ((evlen _).sec_le_profile _
      (R.depth_nonneg _ q0) (R.depth_strictMono _ hr))) (anti_slope X j hq.le)
  · intro b hb
    obtain ⟨l,u,⟨hl,hu⟩,H⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (hc.tendsto.eventually (gt_mem_nhds hb))
    obtain ⟨q,hq,hqt⟩ := exists_rat_btwn (max_lt ht hl)
    obtain ⟨q0,lq⟩ := max_lt_iff.mp hq
    obtain ⟨r,hr,hrt⟩ := exists_rat_btwn hqt
    have b' := (A.length.sec_le_profile X q0.le hr).trans_lt (H ⟨lq,hqt.trans hu⟩)
    filter_upwards [(A.sec_mesh X q r).eventually (gt_mem_nhds b')] with j bj
    exact lt_of_le_of_lt (anti_slope X j hrt.le)
      (lt_of_le_of_lt ((evlen _).profile_le_sec _ (R.depth_nonneg _ q0.le)
        (R.depth_strictMono _ hr)) bj)

theorem slope_budget : ∃ b, 0 ≤ b ∧ ∀ᶠ j in A.v.f, ∀ t, ‖slope X j t‖ ≤ b := by
  obtain ⟨b,b0,h⟩ := (R.rep_moderate X).2.pos
  refine ⟨b,b0.le,(A.ae _ h).mono fun j hj t => ?_⟩
  unfold slope
  rw [Real.norm_of_nonneg ((evlen _).profile_nonneg _ _), ← Length.profile_clamp]
  exact ((evlen _).profile_anti _ (le_max_right _ _)).trans hj

theorem tendsto_reflected {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun j => ∫ t in (0:ℝ)..d, slope X j (d-t) * slope Y j t) A.v.f
      (𝓝 (∫ t in (0:ℝ)..d, A.length.profile X (d-t) * A.length.profile Y t)) := by
  obtain ⟨a,a0,ha⟩ := A.slope_budget X
  obtain ⟨b,b0,hb⟩ := A.slope_budget Y
  let s := {j | (∀ t, ‖slope X j t‖ ≤ a) ∧ ∀ t, ‖slope Y j t‖ ≤ b}
  let l := mesh A X ⊓ mesh A Y ⊓ 𝓟 s
  have lx : l ≤ mesh A X := inf_le_of_left_le inf_le_left
  have ly : l ≤ mesh A Y := inf_le_of_left_le inf_le_right
  simp only [intervalIntegral.integral_of_le hd, integral_Ioc_eq_integral_Ioo]
  have h : A.v.f ≤ l :=
    le_inf (le_inf (le_mesh ..) (le_mesh ..)) (le_principal_iff.mpr (ha.and hb))
  refine Tendsto.mono_left ?_ h
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => a*b)
  · refine Eventually.of_forall fun j => ?_
    exact (((anti_slope X j).measurable.comp (measurable_const.sub measurable_id)).mul
      (anti_slope Y j).measurable).aestronglyMeasurable
  · have hs : ∀ᶠ j in l, j ∈ s := le_principal_iff.mp inf_le_right
    filter_upwards [hs] with j hj
    refine Eventually.of_forall fun t => ?_
    exact (norm_mul_le ..).trans (mul_le_mul (hj.1 _) (hj.2 _) (norm_nonneg _) a0)
  · exact integrable_const _
  · have x : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioo 0 d),
        ContinuousAt (A.length.profile X) (d-t) :=
      ((A.length.profile_anti X).countable_not_continuousAt.preimage
        (show Function.Injective (fun t => d-t) from fun t u e => by dsimp at e; linarith)).measure_zero _
    have y : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioo 0 d), ContinuousAt (A.length.profile Y) t :=
      (A.length.profile_anti Y).countable_not_continuousAt.measure_zero _
    filter_upwards [ae_restrict_mem measurableSet_Ioo,x,y] with t ht cx cy
    exact ((slope_mesh A X (sub_pos.mpr ht.2) cx).mono_left lx).mul
      ((slope_mesh A Y ht.1 cy).mono_left ly)

end
end OAI.NumberTheory.Langlands.LocalRecipe.Reader
