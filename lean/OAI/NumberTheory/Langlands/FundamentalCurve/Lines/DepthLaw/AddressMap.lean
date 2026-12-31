module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Lines.DepthLaw.AddressFound

import OAI.NumberTheory.Langlands.Profile.Plateaux
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

/-!
By testing on continuous profiles, the address pushforward is the
given measure; by density in L¹ the depth formula holds ae.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Lines.DepthLaw

open _root_.MeasureTheory Set Filter TimeGroup ArithmeticIntersections Arith

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]
  {R : Arith} {L : Lines G R}
  {U : Profile.Cell G} {hU : 0 < U.size}
  (D : L.DepthLaw U hU)
include D

local notation "μ" => ENNReal.ofReal U.size • Place.law (L.box U hU)
local notation "κ" => Measure.restrict (kappa G) (U : Set _)

omit [T2Space G] [SecondCountableTopology G] in
private theorem mean' (p : Profile G) :
    ∫ e, L.depth e p ∂μ = ∫ z, p z ∂κ := by
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hU.le, D.mean]

private theorem map : (μ).map L.addr = κ := by
  let : IsFiniteMeasure (μ) := ⟨by simp⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  have hc : Continuous fun z => (f z : ℝ) :=
    NNReal.continuous_coe.comp f.continuous
  let p : Profile G :=
    ⟨_, .of_continuous hc (f.hasCompactSupport.comp_left NNReal.coe_zero),
      fun _ => NNReal.coe_nonneg _⟩
  rw [integral_map D.continuous_addr.measurable.aemeasurable hc.aestronglyMeasurable]
  exact Eq.trans (integral_congr_ae (.of_forall fun e => (D.depth_eq e p hc.continuousAt).symm))
    (D.mean' p)

private theorem attach {z} (hz : z ∈ interior (U : Set _)) :
    ∃ e, L.addr (hU := hU) e = z := by
  by_contra hn
  let S := interior (U : Set _) \ range (L.addr (hU := hU))
  have hS : IsOpen S := isOpen_interior.sdiff
    (isCompact_range D.continuous_addr).isClosed
  have h0 : (κ) S = 0 := by
    rw [← D.map, Measure.map_apply D.continuous_addr.measurable hS.measurableSet]
    have h : L.addr (hU := hU) ⁻¹' S = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun e he => he.2 ⟨e,rfl⟩)
    rw [h, measure_empty]
  rw [Measure.restrict_apply hS.measurableSet,
    inter_eq_self_of_subset_left (show S ⊆ U from fun x hx => interior_subset hx.1)] at h0
  exact (hS.measure_pos _ ⟨z,hz,hn⟩).ne' h0

omit [T2Space G] [SecondCountableTopology G] in
private theorem dint (p : Profile G) : Integrable (fun e => L.depth e p) (μ) :=
  (D.integrable p).smul_measure ENNReal.ofReal_ne_top

omit [T2Space G] [SecondCountableTopology G] in
private theorem depth_dist (p q : Profile G) :
    ∫ e, |L.depth e p - L.depth e q| ∂μ = ∫ z, |p z - q z| ∂κ := by
  calc
    _ = ∫ e, (L.depth e (p ⊔ q) - L.depth e (p ⊓ q)) ∂μ := by
      refine integral_congr_ae (.of_forall fun e => ?_)
      dsimp only
      rw [D.sup, D.inf, max_sub_min_eq_abs, abs_sub_comm]
    _ = _ := by
      rw [integral_sub (D.dint _) (D.dint _), D.mean', D.mean',
        ← integral_sub (p ⊔ q).integrable.restrict (p ⊓ q).integrable.restrict]
      exact integral_congr_ae (.of_forall fun z =>
        (max_sub_min_eq_abs (p z) (q z)).trans (abs_sub_comm ..))

private theorem depth_ae (p : Profile G) :
    ∀ᵐ e ∂(L.box U hU).law, L.depth e p = p (L.addr e) := by
  have hm := D.continuous_addr.measurable
  have ip (q : Profile G) : Integrable (fun e => q (L.addr e)) (μ) := by
    refine (integrable_map_measure q.measurable.aestronglyMeasurable hm.aemeasurable).mp ?_
    rw [D.map]
    exact q.integrable.restrict
  have i : Integrable (fun e => |L.depth e p - p (L.addr e)|) (μ) :=
    ((D.dint p).sub (ip p)).abs
  have h : ∫ e, |L.depth e p - p (L.addr e)| ∂μ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add ?_) (integral_nonneg fun _ => abs_nonneg _)
    intro ε hε
    obtain ⟨q, (hq : Continuous q.toFun), hqp⟩ :=
      Metric.mem_closure_iff.mp (Profile.dense_via_compact p) _ (half_pos hε)
    have i₁ : Integrable (fun e => |L.depth e p - L.depth e q|) (μ) :=
      ((D.dint p).sub (D.dint q)).abs
    have i₂ : Integrable (fun e => |p (L.addr e) - q (L.addr e)|) (μ) :=
      ((ip p).sub (ip q)).abs
    calc
      _ ≤ ∫ e, (|L.depth e p - L.depth e q| + |p (L.addr e) - q (L.addr e)|) ∂μ := by
        apply integral_mono i (i₁.add i₂)
        intro e
        simp only [Pi.add_apply]
        rw [D.depth_eq e q hq.continuousAt, abs_sub_comm (p _) (q _)]
        exact abs_sub_le ..
      _ ≤ _ := by
        have haddr : ∫ e, |p (L.addr e) - q (L.addr e)| ∂μ = ∫ z, |p z - q z| ∂κ := by
          rw [← D.map]
          exact (integral_map hm.aemeasurable
            (p.measurable.sub q.measurable).norm.aestronglyMeasurable).symm
        rw [integral_add i₁ i₂, D.depth_dist, haddr]
        have hl : ∫ z, |p z - q z| ∂κ ≤ dist p q := by
          rw [Profile.dist_eq]
          exact setIntegral_le_integral (p.integrable.sub q.integrable).norm
            (.of_forall fun _ => abs_nonneg _)
        linarith only [hqp, hl]
  have ha : ∀ᵐ e ∂μ, L.depth e p = p (L.addr e) :=
    ((integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) i).mp h).mono
      fun _ he => sub_eq_zero.mp (abs_eq_zero.mp he)
  rw [ae_iff, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at ha
  exact ae_iff.mpr (ha.resolve_left (ENNReal.ofReal_pos.mpr hU).ne')

public theorem address : L.Address U hU where
  continuous := D.continuous_addr
  mem e := D.mem e
  exists_eq := D.attach
  map := D.map
  trace := D.trace
  depth_continuous := D.continuous
  depth_ae := D.depth_ae
  depth_eq e := D.depth_eq e _

end OAI.NumberTheory.Langlands.FundamentalCurve.Lines.DepthLaw
