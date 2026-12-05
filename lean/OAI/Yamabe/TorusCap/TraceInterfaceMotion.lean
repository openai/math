module
public import OAI.Yamabe.TorusCap.TraceInterface
public import OAI.Yamabe.TorusCap.LowModeAnalysis.Displace

namespace OAI

/-! Closedness as the center moves across spectral thresholds.
The hard modes vary continuously locally; on the finite set of modes
crossing a threshold use soft displacement. In particular, support
is a closed condition even though the individual spectral projections
need not be continuous across thresholds. -/

public noncomputable section
namespace Yamabe.TorusCap
open Yamabe Monopole Chambers Filter
open scoped Topology

set_option maxSynthPendingDepth 8

open TangentialTrace in
theorem eventually_support_lowMode (r : TorusAngles) :
    ∀ᶠ t in 𝓝 r, ∀ u, Supported t u →
      Supported r (referenceTrace r + projection r .low (u - referenceTrace t)) := by
  filter_upwards [eventually_lowModeCubic r] with t ht u hu
  obtain ⟨hx, hc⟩ := ht (u - referenceTrace t) hu.n_zero hu.l_zero hu.x_zero
  constructor
  · simp
  · simp
  · simpa using hx
  · simpa using hu.cubic.trans_eq hc.symm

namespace TangentialTrace

private theorem projection_hard_lim {ι : Type*} {F : Filter ι} [F.NeBot]
    {t : ι → TorusAngles} {r : TorusAngles} (ht : Tendsto t F (𝓝 r))
    {q : ι → TangentialTrace} {u : TangentialTrace} (hq : Tendsto q F (𝓝 u))
    {s : SpectralComponent} (hs : s ≠ .low)
    (hz : ∀ᶠ i in F, projection (t i) s (q i) = 0) :
    projection r s u = 0 := by
  have hc : Continuous (fun p : (TangentialTrace →L[ℝ] TangentialTrace) × TangentialTrace => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hp := (hc.tendsto _).comp (((contDiffAt_projection r s).continuousAt.tendsto.comp ht).prodMk_nhds hq)
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
    _root_.sub_apply, one_apply_eq_self,
    map_sub, projection_projection, hs, ite_false, sub_zero] at hp
  apply tendsto_nhds_unique hp
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hz] with i hi
  rw [projection_comm_lowMode, hi, map_zero, sub_zero]

end TangentialTrace

open TangentialTrace in
theorem Supported.lim {ι : Type*} {F : Filter ι} [F.NeBot]
    {t : ι → TorusAngles} {r : TorusAngles} (ht : Tendsto t F (𝓝 r))
    {q : ι → TangentialTrace} {u : TangentialTrace} (hq : Tendsto q F (𝓝 u))
    (h : ∀ᶠ i in F, Supported (t i) (q i)) :
    Supported r u := by
  have hd := hq.sub ((referenceTrace.continuous.tendsto _).comp ht)
  have he : ∀ᶠ i in F, axialProjection r (q i - referenceTrace (t i)) = 0 ∧
      0 ≤ lowModeCubic (transverseProjection r (q i - referenceTrace (t i))) (spinorProjection r (q i - referenceTrace (t i))) := by
    filter_upwards [h, ht.eventually (eventually_lowModeCubic r)] with i hi hδ
    obtain ⟨hx, hc⟩ := hδ (q i - referenceTrace (t i)) hi.n_zero hi.l_zero hi.x_zero
    exact ⟨hx, hi.cubic.trans_eq hc.symm⟩
  constructor
  · apply Subtype.ext
    rw [coe_n]
    refine projection_hard_lim ht hd (by decide) ?_
    filter_upwards [h] with i hi
    rw [← coe_n, Function.comp_apply, hi.n_zero]
    rfl
  · apply Subtype.ext
    rw [coe_l]
    refine projection_hard_lim ht hd (by decide) ?_
    filter_upwards [h] with i hi
    rw [← coe_l, Function.comp_apply, hi.l_zero]
    rfl
  · exact tendsto_nhds_unique (((axialProjection r).continuous.tendsto _).comp hd)
      (tendsto_const_nhds.congr' (he.mono fun _ hi => hi.1.symm))
  · have hc : Continuous (fun a => lowModeCubic (transverseProjection r a) (spinorProjection r a)) :=
      continuous_lowModeCubic.comp
        (((transverseProjection r).continuous.subtype_val).prodMk ((spinorProjection r).continuous.subtype_val))
    exact ge_of_tendsto ((hc.tendsto _).comp hd) (he.mono fun _ hi => hi.2)

theorem isClosed_supported : IsClosed {p : TorusAngles × TangentialTrace | Supported p.1 p.2} :=
  isClosed_iff_frequently.mpr fun p hp => by
    -- pass to limit along nhdsWithin
    let S := {p : TorusAngles × TangentialTrace | Supported p.1 p.2}
    have : (𝓝[S] p).NeBot := frequently_mem_iff_neBot.mp hp
    exact Supported.lim (continuous_fst.continuousWithinAt (s := S) (x := p))
      continuous_snd.continuousWithinAt self_mem_nhdsWithin

theorem isClosed_transmission (t : TorusAngles) :
    IsClosed {p : ℝ × TangentialTrace × TangentialTrace | Transmission t p.1 p.2.1 p.2.2} := by
  simp only [transmission_iff, Set.ofPred_and]
  repeat' first | apply IsClosed.inter | apply isClosed_eq
  all_goals fun_prop

namespace TangentialTrace
open LowModes

private theorem reject_hard (t)
    (rz : transverseSpace t →L[ℝ] transverseSpace t) (rw : spinorSpace t →L[ℝ] spinorSpace t)
    (u : TangentialTrace) (hu : projection t .low u = 0) :
    reject t rz rw u = u - projection t .positive u := by
  have hx : axialProjection t u = 0 := by simpa using congrArg (axialProjection t) hu
  have hz : transverseProjection t u = 0 := by simpa using congrArg (transverseProjection t) hu
  have hw : spinorProjection t u = 0 := by simpa using congrArg (spinorProjection t) hu
  apply ext_split t <;> simp [hx, hz, hw]

/-- Within a chamber (including faces), soft flag rejection exactly fits the
near-threshold limits of the hard projectors, giving a continuous projection. -/
theorem continuousOn_reject (ch : Chamber) :
    ContinuousOn (fun t => reject t (rejZ t) (rejW ch t)) ch.cell := by
  intro r hr
  let R (t) := reject t (rejZ t) (rejW ch t)
  let S := projection r .low
  have hc : ContinuousAt (fun t => (R r ∘L S) +
      ((1 - S) - projection t .positive ∘L (1 - S))) r :=
    continuousAt_const.add (continuousAt_const.sub (contDiffAt_projection r .positive).continuousAt)
  refine hc.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hr
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (eventually_projection_lowMode r),
    mem_nhdsWithin_of_mem_nhds (eventually_reject hr)] with t ht hsub hstab
  apply ContinuousLinearMap.ext
  intro u
  change R t u = R r (S u) + ((u - S u) - projection t .positive (u - S u))
  have hu : projection t .low (u - S u) = 0 := by simp [S, hsub]
  rw [← reject_hard t (rejZ t) (rejW ch t) _ hu]
  change _ = R r (S u) + R t (u - S u)
  rw [show R r (S u) = R t (S u) from (hstab ht u).symm, ← map_add, add_sub_cancel]

end TangentialTrace
end Yamabe.TorusCap

end

end OAI
