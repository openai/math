module

public import OAI.Yamabe.TorusCap.Marking.LabelBasic
public import OAI.Yamabe.TorusCap.DiskBundle.SpinReference
import OAI.Yamabe.TorusCap.DiskBundle.SpinHolonomy
import OAI.Yamabe.TorusCap.DiskBundle.SpinClassify
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms

/-!
Capture argument.
-/

namespace OAI

public section
namespace Yamabe.TorusCap.Marking.Label

open Yamabe.Monopole Yamabe.Manifolds Yamabe.TorusCap.Chambers
open Filter Topology

theorem lift_reference (t : TorusAngles) : liftedHolonomy
    (DiskBundle.referenceConfiguration t) = base t :=
  Prod.ext ((DiskBundle.liftHolonomy_referenceConfiguration_loopA t).trans (liftedExponential_eq t)) (DiskBundle.liftHolonomy_referenceConfiguration_loopB t)

theorem mark_reference (p : Slope) (t : TorusAngles) :
    MarkedConfiguration p t (DiskBundle.referenceConfiguration t) :=
  mark_of_conj (by rw [lift_reference])

/-- Distance to central element is a conjugacy invariant, so even when the
conjugators are uncontrolled, limits conjugated to a central limit coincide. -/
theorem eq_of_conj_limit {I : Type} {l : Filter I} [l.NeBot] {x z : GaugeGroup} {f g : I → GaugeGroup}
    (hz : ∀ a, Commute z a)
    (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 z))
    (e : ∀ᶠ i in l, IsConj (f i) (g i)) :
    x = z := by
  rw [← dist_eq_zero]
  apply tendsto_nhds_unique (hf.dist tendsto_const_nhds)
  apply (tendsto_iff_dist_tendsto_zero.mp hg).congr'
  filter_upwards [e] with i hi
  exact dist_conj_center hi.symm hz

/-- A conjugacy for pairs with central second component can be chosen simultaneous. -/
theorem common_conjugator {t : TorusAngles} {x v : LiftedPair}
    (hv : pairProjection v = 1) (h : IsConj x (v * base t)) :
    ∃ k : UniversalGaugeCover, (k, k) * x * (k, k)⁻¹ = v * base t := by
  obtain ⟨h₁, h₂⟩ := conj_prod.mp h
  obtain ⟨k, hk⟩ := isConj_iff.mp h₁
  refine ⟨k, Prod.ext hk ?_⟩
  apply conj_eq ((isConj_iff.mpr ⟨k, rfl⟩).symm.trans h₂)
  change ∀ a : UniversalGaugeCover, Commute (v.2 * 1) a
  rw [mul_one]
  apply central
  have : coverProjection v.2 = 1 := congrArg Prod.snd hv
  rw [this]
  exact Commute.one_left

/-- At exact lifted conjugacy, flat-limit identification with reference gauge
of exactly specified winding. -/
theorem gauge_reference {d : Configuration DiskBundle} {t : TorusAngles} {v : LiftedPair}
    (hd : Bundle.SmoothConfig 1 ⊤ d) (hflat : (1 : Bundle DiskBundle SpinGaugeGroup).adjointGaugeBundle.curvature d.A = 0) (hspin : d.v = 0)
    (hv : pairProjection v = 1) (h : IsConj (liftedHolonomy d) (v * base t)) :
    ∃ k, Bundle.Gauge 1 1 ⊤ k ∧ Bundle.act 1 1 k d = DiskBundle.referenceConfiguration t ∧ windingPair k * v = 1 := by
  obtain ⟨g, hg⟩ := common_conjugator hv h
  have hd0 : Bundle.SmoothConfig 1 0 d := smoothConfig_zero_of_top hd
  have e := congrArg pairProjection hg
  rw [map_mul, map_mul, map_inv, coverProjection_liftedHolonomy hd0, map_mul, hv, one_mul, coverProjection_base] at e
  have e₂ : (holonomyPair d).2 = 1 := by
    apply isConj_one_left.mp
    exact isConj_iff.mpr ⟨coverProjection g, congrArg Prod.snd e⟩
  obtain ⟨k, hksm, hkrot, eb, ek⟩ := DiskBundle.exists_gauge hd hflat hspin (coverProjection g)
    (congrArg Prod.fst e) e₂
  have hk : Bundle.Gauge 1 1 ⊤ k :=
    ⟨(Bundle.smoothFrame_one.mpr hksm).smoothBundleMap, hkrot⟩
  refine ⟨k, hk, ek, ?_⟩
  have el := liftedHolonomy_act hd0 (hk.of_le le_top) g (by rw [eb, SpinGaugeGroup.vert_gauge])
  rw [ek, lift_reference, hg, ← mul_assoc] at el
  exact mul_right_cancel (el.symm.trans (one_mul _).symm)

theorem capture {p : Slope} {t : TorusAngles} (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
    {I : Type} (U : Ultrafilter I)
    {c : I → Configuration DiskBundle} {g : I → DiskBundle → SpinGaugeGroup}
    (h : ∀ᶠ i in (U : Filter I),
      Bundle.SmoothConfig 1 ⊤ (c i) ∧ MarkedConfiguration p t (c i) ∧ Bundle.Gauge 1 1 ⊤ (g i))
    {d : Configuration DiskBundle} (hd : Bundle.SmoothConfig 1 ⊤ d)
    (hconv : ∀ x, Bundle.ConfigFamilyAt 1 ⊤
      (FilterLimit.extend (fun i => Bundle.act 1 1 (g i) (c i)) d) (.limitPoint : FilterLimit (U : Filter I)) x)
    (hflat : (1 : Bundle DiskBundle SpinGaugeGroup).adjointGaugeBundle.curvature d.A = 0)
    (hspin : d.v = 0)
    (hA : Tendsto (fun i => (holonomyPair (c i)).1 ^ p.multiplicity) (U : Filter I) (𝓝 GaugeGroup.z))
    (hB : Tendsto (fun i => (holonomyPair (c i)).2) (U : Filter I) (𝓝 1)) :
    ∃ k : DiskBundle → SpinGaugeGroup, Bundle.Gauge 1 1 ⊤ k ∧ Bundle.act 1 1 k d = DiskBundle.referenceConfiguration t ∧
      ∀ᶠ i in (U : Filter I), HomotopicToOne (k * g i) := by
  let x i := pairProjection (liftedHolonomy (Bundle.act 1 1 (g i) (c i)))
  have hd0 : Bundle.SmoothConfig 1 0 d := smoothConfig_zero_of_top hd
  have ex : ∀ᶠ i in (U : Filter I), IsConj (x i) (holonomyPair (c i)) := by
    filter_upwards [h] with i ⟨hc, _, hg⟩
    have hc0 : Bundle.SmoothConfig 1 0 (c i) := smoothConfig_zero_of_top hc
    have e := pairProjection.map_isConj (conj_act hc0 (hg.of_le le_top)).symm
    rw [map_mul, windingPair_ker hg, one_mul, coverProjection_liftedHolonomy hc0] at e
    exact e
  have core : CoreHolonomy p (pairProjection (liftedHolonomy d)) := by
    have hx : Tendsto x (U : Filter I) (𝓝 (pairProjection (liftedHolonomy d))) :=
      (pairProjection_continuous.tendsto _).comp (tendsto_liftedHolonomy hconv)
    rw [nhds_prod_eq] at hx
    constructor
    · apply eq_of_conj_limit (fun g => (GaugeGroup.commute_z g).symm) (hx.fst.pow p.multiplicity) hA
      filter_upwards [ex] with i e using (conj_prod.mp e).1.pow _
    · apply eq_of_conj_limit Commute.one_left hx.snd hB
      filter_upwards [ex] with i e using (conj_prod.mp e).2
  have hw : holonomyPair d ∈ window p := by
    rw [← coverProjection_liftedHolonomy hd0]
    exact mem_window_of_core core

  obtain ⟨v, hv, hn, ev⟩ := mark_limit ht U h hd hconv hw
  have hcj : IsConj (liftedHolonomy d) (v * base t) := by
    refine near_unique core ?_ (Near.of_conj (.refl _) (separationRadius_pos p)) hn
    rw [map_mul, hv, one_mul]
    exact base_core ht

  obtain ⟨k, hk, ek, he⟩ := gauge_reference hd hflat hspin hv hcj
  refine ⟨k, hk, ek, ?_⟩
  filter_upwards [h, ev] with i ⟨_, _, hg⟩ e
  apply null_mul hk hg
  rw [e, he]

end Yamabe.TorusCap.Marking.Label

end
end OAI
