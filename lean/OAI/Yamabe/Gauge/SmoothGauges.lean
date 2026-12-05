module

public import OAI.Yamabe.Gauge.LieGroup
public import OAI.Yamabe.Manifolds.Bundle.MixedMaps
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.Gauge.GroupSmoothness
import OAI.Yamabe.Gauge.MatrixNeighborhood

namespace OAI

/-!
Additional gauge-group results including density of smooth sections.
-/

noncomputable section

namespace Yamabe.Gauge.SobolevGaugeGroup

open MatrixModel
open Yamabe.Manifolds Yamabe.Monopole
open Filter Topology
open scoped Yamabe.NormedInstances
open Yamabe.Sobolev

attribute [local instance] nonempty_tube

sobDomain X
variable [CompactSpace X] (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] (m : ℕ) [HighOrder m]

/-! ## Regularity -/

public theorem sobolevGauge_iff_mixedMap {u : X → SpinGaugeGroup}
    (hrot : ∀ x, SpinGaugeGroup.rot (u x) = 1) :
    SobolevGauge B m u ↔ ∀ x, B.MixedMap B ⊤ m (fun (_ : ℝ) => u) 0 x :=
  sobolevGauge_iff hrot

public theorem sobolevGauge_of_smooth {u : X → SpinGaugeGroup}
    (hrot : ∀ x, SpinGaugeGroup.rot (u x) = 1)
    (hu : B.SmoothBundleMap B (m : ℕ∞) u) : SobolevGauge B m u := by
  have hm (x : X) : B.MixedMap B 0 m (fun (_ : ℝ) => u) 0 x := by
    refine ⟨MixedRegularityWithin.space ?_⟩
    rw [zero_add]
    exact hu x
  exact of_mixedMap hm hrot

/-- Near the identity, all values lie in any prescribed identity neighborhood,
despite the possible discontinuity of reference frames. -/
public theorem eventually_forall_mem
    (U : Set SpinGaugeGroup) (hU : U ∈ 𝓝 1) :
    ∀ᶠ g : SobolevGaugeGroup B m in 𝓝 1, ∀ x, g x ∈ U :=
  small_gauge _ (fun _ => rfl) hU

/-- Near the identity the logarithm is pointwise. -/
public theorem log_val_ee :
    ∀ᶠ g : SobolevGaugeGroup B m in 𝓝 1, ∀ x,
      (Lie.log (SobolevGaugeGroup B m) g) x = (Lie.log SpinGaugeGroup (g x)).2 :=
  (log_spec _ (fun _ => rfl)).2

public theorem continuous_eval_one [Fact ((1 : Bundle X SpinGaugeGroup).Regular ⊤)] :
    Continuous (fun p : SobolevGaugeGroup (1 : Bundle X SpinGaugeGroup) m × X => p.1 p.2) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨g, x⟩
  simpa only [Bundle.frame_one, inv_one, one_mul, mul_one] using MixedRegularity.continuousAt (mixedMap_id g x).frame

variable {B m}

public theorem hSm (g : SobolevGaugeGroup B m) {k : ℕ} (h : k + 3 ≤ m) :
    B.SmoothBundleMap B k g.val :=
  fun x => (mixedMap_id g x).right k h

/-! ## Families -/

section
variable {T : Type} [TopologicalSpace T] [Space T]
    {n : ℕ∞} {s : Set T} {t : T}

public theorem smoothWithin_iff_hMixW {f : T → SobolevGaugeGroup B m} :
    SmoothWithin n f s t ↔ ∀ x, B.MixedMapWithin B n m (fun t => (f t).val) s t x :=
  smoothWithin_iff

variable (B m)

public theorem hMixW_iff {u : T → X → SpinGaugeGroup}
    (hrot : ∀ᶠ t in 𝓝[insert t s] t, ∀ x, SpinGaugeGroup.rot (u t x) = 1) :
    (∀ x, B.MixedMapWithin B n m u s t x) ↔
      (∀ᶠ t in 𝓝[insert t s] t, SobolevGauge B m (u t)) ∧ SmoothWithin n (fun t => pack B m (u t)) s t := by
  rw [smoothWithin_iff_hMixW]
  have aux (h : ∀ᶠ t in 𝓝[insert t s] t, SobolevGauge B m (u t)) (x : X) :
      ∀ᶠ p in 𝓝[insert t s ×ˢ Set.univ] (t, x),
        pack B m (u p.1) p.2 = u p.1 p.2 := by
    have ht : Tendsto Prod.fst (𝓝[insert t s ×ˢ Set.univ] (t, x)) (𝓝[insert t s] t) :=
      continuousWithinAt_fst.tendsto_nhdsWithin (fun _ hp => hp.1)
    exact (ht.eventually h).mono fun p hp => congrFun (val_pack hp) p.2
  constructor
  · intro hm
    have h := eventually_sobolevGauge hm hrot
    exact ⟨h, fun x => (hm x).congr (aux h x)⟩
  · rintro ⟨h, hm⟩ x
    exact (hm x).congr ((aux h x).mono fun _ => Eq.symm)

/-- A smooth family lifts smoothly to the gauge group. -/
public theorem exists_smooth_family {u : T → X → SpinGaugeGroup}
    (hrot : ∀ t x, SpinGaugeGroup.rot (u t x) = 1)
    (hu : (B.pull Prod.snd).SmoothBundleMap (B.pull Prod.snd) ⊤ (fun p : T × X => u p.1 p.2)) :
    ∃ f : T → SobolevGaugeGroup B m, (∀ t x, f t x = u t x) ∧ Smooth ⊤ f := by
  have hm (t : T) (x : X) : B.MixedMap B ⊤ m u t x := by
    apply Bundle.MixedMapWithin.of_joint
    simp only [top_add, Set.insert_eq_of_mem (Set.mem_univ t), Set.univ_prod_univ]
    exact hu (t, x)
  exact ⟨fun t => mk _ (of_mixedMap (hm t) (hrot t)), fun _ _ => rfl, smooth_gaugeGroup hm⟩

end

/-! ## Lowering -/

variable (B m)

public theorem exists_lower (l : ℕ) [HighOrder l] (h : l ≤ m) :
    ∃ f : SobolevGaugeGroup B m →G SobolevGaugeGroup B l, ∀ g, (f g).val = g.val := by
  have hm (g : SobolevGaugeGroup B m) (x : X) : B.MixedMap B ⊤ l val g x :=
    (mixedMap_id g x).lower h
  exact ⟨{
    toFun := fun g => mk _ (of_mixedMap (hm g) g.rot)
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    smooth' := smooth_gaugeGroup hm
  }, fun _ => rfl⟩

public theorem compact_of_lower (l : ℕ) [HighOrder l] (hlt : l < m)
    (L : Lie (SobolevGaugeGroup B m) →L[ℝ] Lie (SobolevGaugeGroup B l))
    (hL : ∀ ξ x, L ξ x = ξ x) : IsCompactOperator L := by
  have he : L = B.gaugeAlgebraBundle.lower m l :=
    ContinuousLinearMap.ext fun ξ => HilbertSections.ext fun x =>
      (hL ξ x).trans (Bundle.lower_apply regular_gaugeAlgebraBundle hlt.le ξ x).symm
  rw [he]
  exact Bundle.compact_lower regular_gaugeAlgebraBundle hlt

/-! ## Projection neighborhoods and density -/

namespace MatrixModel.ProjectionNeighborhood

variable {B m} (τ : ProjectionNeighborhood)

private def retract (v : (matrices B).SobolevSections m) : SobolevGaugeGroup B m :=
  pack B m (τ.r ∘ v.val)

private theorem retract_spec (v : (matrices B).SobolevSections m) (hv : ∀ x, v x ∈ τ.W) :
    (τ.retract v).val = τ.r ∘ v.val ∧ SmoothAt ⊤ τ.retract v := by
  have hm (x : X) : B.MixedMap B ⊤ m (fun w => τ.r ∘ w.val) v x :=
    τ.hMixW_r (mixedSection_id good_matrices v x) (hv x)
  refine ⟨val_pack (of_mixedMap hm (fun x => τ.rot (v x)) : _), ?_⟩
  have hr (w : (matrices B).SobolevSections m) (x : X) : SpinGaugeGroup.rot ((τ.r ∘ w.val) x) = 1 := τ.rot _
  exact ((hMixW_iff B m (.of_forall hr)).mp hm).2

end MatrixModel.ProjectionNeighborhood

local notation "M" => (Spinor →L[ℝ] Spinor)

/-- A smooth equivariant retraction near the matrix image of the kernel group.
Its pointwise application retracts the corresponding neighborhood of Sobolev matrices. -/
public theorem exists_retract :
    ∃ (W : Set M) (r : M → SpinGaugeGroup) (R : (B.positiveSpinors.hom B.positiveSpinors).SobolevSections m → SobolevGaugeGroup B m),
      IsOpen W ∧ SmoothOn ⊤ r W ∧ (∀ A, SpinGaugeGroup.rot (r A) = 1) ∧
      (∀ g : SpinGaugeGroup, SpinGaugeGroup.rot g = 1 →
        (SpinGaugeGroup.pos g : M) ∈ W ∧ r (SpinGaugeGroup.pos g) = g) ∧
      (∀ c : SpinGaugeGroup, ∀ A ∈ W,
        let A' := ((SpinGaugeGroup.pos c).arrowCongr (SpinGaugeGroup.pos c)) A
        A' ∈ W ∧ r A' = c * r A * c⁻¹) ∧
      IsOpen {v : (B.positiveSpinors.hom B.positiveSpinors).SobolevSections m | ∀ x, v x ∈ W} ∧
      SmoothOn ⊤ R {v | ∀ x, v x ∈ W} ∧
      (∀ v : (B.positiveSpinors.hom B.positiveSpinors).SobolevSections m, (∀ x, v x ∈ W) → ∀ x, R v x = r (v x)) := by
  obtain ⟨τ⟩ := nonempty_tube
  exact ⟨τ.W, τ.r, τ.retract, τ.isOpen, τ.smooth, τ.rot,
    fun g hg => ⟨τ.mem g hg, τ.left g hg⟩,
    fun c _ hA => ⟨τ.stable c hA, τ.equivariant c hA⟩,
    τ.isOpen_glo,
    fun v hv => (τ.retract_spec v hv).2.smoothWithin,
    fun v hv => congrFun (τ.retract_spec v hv).1⟩

public theorem dense_smooth : Dense {g : SobolevGaugeGroup B m | B.SmoothBundleMap B ⊤ g.val} := by
  obtain ⟨τ⟩ := nonempty_tube
  intro g
  have hw (x : X) : g.matrix x ∈ τ.W := τ.mem _ (g.rot x)
  have hr : τ.retract g.matrix = g := by
    apply val_injective
    rw [(τ.retract_spec _ hw).1]
    exact funext fun x => τ.left _ (g.rot x)
  have ht := (τ.retract_spec _ hw).2.continuousAt.tendsto
  rw [hr] at ht
  refine mem_closure_iff_nhds.mpr ?_
  intro U hU
  obtain ⟨v, ⟨hv, hv'⟩, hs⟩ :=
    mem_closure_iff_nhds.mp (Bundle.dense_smoothSection good_matrices g.matrix) _
      (inter_mem (τ.isOpen_glo.mem_nhds hw) (ht hU))
  refine ⟨τ.retract v, hv', ?_⟩
  change B.SmoothBundleMap B ⊤ (τ.retract v).val
  rw [(τ.retract_spec v hv).1]
  exact τ.hSm_r hs hv

end Yamabe.Gauge.SobolevGaugeGroup

end
end OAI
