module

public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeRegular
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.ConfigurationJoin
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.TransportLaws
import OAI.Yamabe.Manifolds.FiniteProducts
public import OAI.Yamabe.TorusCap.Boundary.GaugeOnData
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeWave
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeCovariantDerivative
import OAI.Yamabe.TorusCap.Boundary.GaugeOnCylinder
import OAI.Yamabe.TorusCap.TangentialFiber.Isometry
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.TorusCap.Boundary.CollarCut
import OAI.Yamabe.TorusCap.Boundary.GaugeTube
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Tube.Differential

namespace OAI

/-!
# Temporal gauge representatives

* temporal gauge representatives are C⁵ on the measurement slab.
* The temporal gauging construction intertwines arbitrary changes of
  gauge with tangentially-dependent (constant in time) changes of gauge:
  the new gauge is just restriction to the seam extended constantly.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

noncomputable section

namespace Yamabe.TorusCap.Boundary.TemporalGauge.Construction

open Manifolds Monopole Collar Set Filter Topology

open Bundle

variable {side : Side} {z z' : Configuration Cyl}

public theorem xo_temp (hz : P0.SmoothConfigOn 6 z (slab side)) :
    P0.SmoothConfigOn 5 (temp side z) (slab side) :=
  (hz.of_le (by decide : (5 : ℕ∞) ≤ 6)).actWithin (ud_slab _) regularOn_one regularOn_one
    (ho_tempGauge hz)

/-- Two fields related by a gauge on the measuring slab. -/
public structure GaugeEquivalence (side : Side) (k : Cyl → SpinGaugeGroup)
    (z z' : Configuration Cyl) : Prop where
  reg : P0.SmoothConfigOn 6 z (slab side)
  gauge : P0.GaugeOn P0 7 k (slab side)
  eqOn : EqOn z' (P0.actWithin P0 k z (slab side)) (slab side)

variable {k : Cyl → SpinGaugeGroup}

public theorem GaugeEquivalence.reg' (h : GaugeEquivalence side k z z') : P0.SmoothConfigOn 6 z'
    (slab side) :=
  (h.reg.actWithin (ud_slab _) regularOn_one regularOn_one h.gauge.smoothBundleMapOn).congr (fun _ hx => h.eqOn hx)

@[expose] public def frozen (k : Cyl → SpinGaugeGroup) (x : Cyl) : SpinGaugeGroup :=
  k (0,x.2)

public theorem GaugeEquivalence.gauge_frozen (h : GaugeEquivalence side k z z') :
    P0.GaugeOn P0 7 (frozen k) (slab side) :=
  h.gauge.pull (smoothOn_const.prodMk smoothOn_id.snd) (fun _ _ => seam_mem_slab _ _)

private theorem GaugeEquivalence.join (h : GaugeEquivalence side k z z') :
    EqOn (joinConn 0 z'.A)
      (P0.gaugeWithin P0 k (joinConn 0 z.A) (slab side)) (slab side) := by
  intro x hx
  have hz' : z'.A x =
      P0.adjointGaugeBundle.gaugeWithin P0.adjointGaugeBundle (SpinGaugeGroup.adj ∘ k) z.A (slab side) x :=
    congrArg Prod.fst (h.eqOn hx)
  have hr : P0.rotationBundle.gaugeWithin P0.rotationBundle (SpinGaugeGroup.rot ∘ k) 0 (slab side) x = (0 : Connection Cyl SO4) x := by
    have he : SpinGaugeGroup.rot ∘ k =ᶠ[𝓝[slab side] x] 1 :=
      eventually_nhdsWithin_of_forall h.gauge.rotationBundle
    rw [gaugeWithin_congr hx he rfl, gaugeWithin_one]
  have hk := (h.gauge.smoothBundleMapOn x hx).of_le (by decide : (1 : ℕ∞) ≤ 7)
  rw [gaugeWithin_joinConn hx (ud_slab _) hk, joinConn_apply, joinConn_apply, hz', hr]

private theorem GaugeEquivalence.compare (h : GaugeEquivalence side k z z') :
    EqOn (tempGauge z' * k) (frozen k * tempGauge z) (slab side) := by
  intro x hx
  have he := parallelTransport_gaugeWithin (ud_slab _) regularOn_one regularOn_one
    (co_join h.reg) (h.gauge.smoothBundleMapOn.of_le (by decide)) h.join (smooth_line x).smoothOn (mapsTo_line hx)
  rw [line_one, line_zero] at he
  simp only [Pi.mul_apply, tempGauge, he, frozen]
  simp [mul_assoc]

public theorem GaugeEquivalence.eqOn_temp (h : GaugeEquivalence side k z z') :
    EqOn (temp side z') (P0.actWithin P0 (frozen k) (temp side z) (slab side)) (slab side) := by
  intro x hx
  have hk := h.gauge.smoothBundleMapOn.of_le (by decide : (1 : ℕ∞) ≤ 7) x hx
  have hf := h.gauge_frozen.smoothBundleMapOn.of_le (by decide : (1 : ℕ∞) ≤ 7) x hx
  have hz := (ho_tempGauge h.reg).of_le (by decide : (1 : ℕ∞) ≤ 6) x hx
  have hz' := (ho_tempGauge h.reg').of_le (by decide : (1 : ℕ∞) ≤ 6) x hx
  unfold temp
  rw [actWithin_congr hx EventuallyEq.rfl (h.eqOn hx),
    ← actWithin_mul hx (ud_slab _) regularWithin_one regularWithin_one regularWithin_one hk hz',
    ← actWithin_mul hx (ud_slab _) regularWithin_one regularWithin_one regularWithin_one hz hf]
  exact actWithin_congr hx (eventually_nhdsWithin_of_forall (fun _ hy => h.compare hy)) rfl

end Yamabe.TorusCap.Boundary.TemporalGauge.Construction

end
end OAI

namespace OAI

/-!
# Size and changes of gauge

Given a change of gauge, the temporal waves match after undoing
one fixed tangential gauge: the change at the initial time.
When this matches the reference fields, this relation gives equal
sizes; it respects each covariant derivative entering the size and
the norm used to measure these.

Furthermore size controls the initial difference from reference.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

noncomputable section

namespace Yamabe.TorusCap.Boundary.TemporalGauge.Construction

open Manifolds Monopole Collar Set Filter Topology

variable {side : Side} {z : Configuration Cyl}

open Bundle

public theorem smoothOn_temp (hz : P0.SmoothConfigOn 6 z (slab side)) :
    SmoothOn 5 (temp side z) (slab side) :=
  xo_iff_smoothOn.mp (xo_temp hz)

private theorem smoothOn_of_ho {n : ℕ∞} {k : Cyl → SpinGaugeGroup} {D : Set Cyl}
    (hk : P0.SmoothBundleMapOn P0 n k D) : SmoothOn n k D :=
  smoothFrameOn_one.mp (smoothBundleMapOn_one_left.mp hk)

/-- Temporal gauge gauge is based at the seam and does not change its tangential data. -/
public theorem temp_start (hz : P0.SmoothConfigOn 6 z (slab side)) (y : Tor3) :
    (pack (temp side z (0,y))).tan = (pack (z (0,y))).tan := by
  have hg := (gaugeOn_tempGauge hz).of_le (by decide : (1 : ℕ∞) ≤ 6)
  have h1 : (fun y => SpinGaugeGroup.vert (tempGauge z (0,y))) = 1 := by
    funext y
    simp [tempGauge_start z]
  rw [temp, tan_pack_actW (ud_slab _) (smoothOn_of_ho hg.smoothBundleMapOn) hg.rotationBundle z (seam_mem_slab _),
    h1, onGauge_one]

public theorem le_size (hz : P0.SmoothConfigOn 6 z (slab side))
    (θ : TorusAngles) (i : Fin 3) {k : ℕ} (hk : k ≤ 4)
    {x : Cyl} (hx : x ∈ slab side) :
    ‖covIter θ i k (wave θ (temp side z) x.1) x.2‖ ≤ size side θ z := by
  rw [size_eq hz]
  exact le_amplitude (smoothOn_temp hz) θ i hk hx

public theorem trace_le_size (hz : P0.SmoothConfigOn 6 z (slab side)) (θ : TorusAngles) (y : Tor3) :
    ‖(pack (z (0,y))).tan - flatReference θ‖ ≤ size side θ z := by
  rw [← temp_start hz]
  have h := le_size hz θ 0 (show 0 ≤ 4 from by decide) (seam_mem_slab side y)
  simpa only [covIter, Function.iterate_zero_apply, wave] using h

/-! ## Gauge invariance -/

variable {k : Cyl → SpinGaugeGroup} {z' : Configuration Cyl}

@[expose] public def seamG (k : Cyl → SpinGaugeGroup) (y : Tor3) : GaugeGroup :=
  SpinGaugeGroup.vert (k (0,y))

private theorem GaugeEquivalence.smooth_seamG (h : GaugeEquivalence side k z z') : Smooth 1
    (seamG k) := by
  have hk := smoothOn_of_ho (h.gauge.smoothBundleMapOn.of_le (by decide : (1 : ℕ∞) ≤ 7))
  exact (SpinGaugeGroup.smooth_vert.of_le le_top).comp (smoothOn_univ.mp
    (hk.comp (smoothOn_const.prodMk smoothOn_id) (fun _ _ => seam_mem_slab _ _)))

private theorem GaugeEquivalence.tan (h : GaugeEquivalence side k z z') {s : ℝ}
    (hs : s ∈ times side) (y : Tor3) :
    (pack (temp side z' (s,y))).tan =
      onGauge (seamG k) (fun w => (pack (temp side z (s,w))).tan) y := by
  have hg := h.gauge_frozen.of_le (by decide : (1 : ℕ∞) ≤ 7)
  have hs' (w) : (s,w) ∈ slab side := mem_slab.mpr hs
  rw [h.eqOn_temp (hs' y)]
  exact tan_pack_actW (ud_slab _) (smoothOn_of_ho hg.smoothBundleMapOn) hg.rotationBundle _ hs' y

private theorem GaugeEquivalence.cov (h : GaugeEquivalence side k z z') {θ φ : TorusAngles}
    (href : onGauge (seamG k) (fun _ => flatReference θ) = fun _ => flatReference φ)
    (i : Fin 3) {j : ℕ} (hj : j ≤ 4) {s : ℝ} (hs : s ∈ times side) :
    covIter φ i j (wave φ (temp side z') s) =
      fun y => TangentialFiber.uniformAct (seamG k y)
        (covIter θ i j (wave θ (temp side z) s) y) := by
  induction j with
  | zero =>
    funext y
    change (pack (temp side z' (s,y))).tan - flatReference φ = TangentialFiber.uniformAct _ _
    have hrefy : onGauge (seamG k) (fun _ => flatReference θ) y = flatReference φ := congrFun href y
    rw [h.tan hs y, ← hrefy, onGauge_sub]
    rfl
  | succ j ih =>
    rw [covIter_succ, ih (by omega)]
    funext y
    rw [covIter_succ]
    exact nablaTangentialFiber_onGauge h.smooth_seamG href i
      (smooth_covIter_wave (smoothOn_temp h.reg) θ i (by omega) hs) y

public theorem GaugeEquivalence.size_eq_of_reference (h : GaugeEquivalence side k z z')
    {θ φ : TorusAngles}
    (href : onGauge (seamG k) (fun _ => flatReference θ) = fun _ => flatReference φ) :
    size side φ z' = size side θ z := by
  rw [size_eq h.reg', size_eq h.reg]
  refine iSup_congr fun p => ?_
  rw [h.cov href _ (by omega) p.2.property.1, TangentialFiber.norm_uniformAct]

public theorem GaugeEquivalence.size_eq_of_start (h : GaugeEquivalence side k z z') (θ : TorusAngles)
    (h1 : ∀ y, k (0,y) = 1) :
    size side θ z' = size side θ z := by
  have he : seamG k = 1 := by
    funext y
    simp [seamG, h1]
  apply h.size_eq_of_reference
  rw [he, onGauge_one]

/-- Comparing two changes of gauge that agree on the seam.
No assumption on action on references. -/
public theorem GaugeEquivalence.same_size (h : GaugeEquivalence side k z z')
    {g : Cyl → SpinGaugeGroup} {z'' : Configuration Cyl} (h' : GaugeEquivalence side g z z'')
    (he : ∀ y, k (0,y) = g (0,y)) (θ : TorusAngles) :
    size side θ z' = size side θ z'' := by
  have hs : seamG k = seamG g := funext fun y => congrArg SpinGaugeGroup.vert (he y)
  have hw {s : ℝ} (hs' : s ∈ times side) :
      wave θ (temp side z') s = wave θ (temp side z'') s := by
    funext y
    rw [wave, h.tan hs', wave, h'.tan hs', hs]
  rw [size_eq h.reg', size_eq h'.reg']
  exact iSup_congr fun p => by rw [hw p.2.property.1]

/-- Locality on the closed slab; handles irregular fields using the cut
in the definition of size. -/
public theorem size_local (he : EqOn z z' (slab side)) (θ : TorusAngles) :
    size side θ z = size side θ z' := by
  by_cases hz : P0.SmoothConfigOn 6 z (slab side)
  · have h : GaugeEquivalence side 1 z z' :=
      ⟨hz, GaugeOn.one, by rw [actWithin_one]; exact he.symm⟩
    exact (h.size_eq_of_start θ (fun _ => rfl)).symm
  · have hz' : ¬ P0.SmoothConfigOn 6 z' (slab side) :=
      fun h => hz (h.congr (fun _ hx => he hx))
    rw [size, ite_eq_right hz, size, ite_eq_right hz']

end Yamabe.TorusCap.Boundary.TemporalGauge.Construction

end
end OAI

namespace OAI

/-!
Transition from tubes to the fixed temporal slab. Helper lemmas for
regularity, flatness, and gauge invariance.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

noncomputable section

namespace Yamabe.TorusCap.Boundary.TemporalGauge.Construction

open Manifolds Monopole Collar Set Filter Topology

open Bundle

venues X E
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {z : Configuration X}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
public theorem cut_regular
    (ht : t.Regular) (hw : 1/8 < t.width) (hB : B.Compatible t) {n : ℕ∞}
    (hz : ∀ x ∈ core t, B.bundle.SmoothConfigAt n z x) :
    P0.SmoothConfigOn n (cutConfig t B z) (slab t.side) := by
  intro p hp
  have hc := (xw_cutConfig_iff ht hB (slab_subset_domain hw hp)).mpr
    (hz _ ⟨p,hp,rfl⟩)
  exact hc.mono hp (ud_slab _) t.uniqueDiffOnLeaves_domain (slab_subset_domain hw) regularWithin_one

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
public theorem cut_v_zero (hv : ∀ x ∈ core t, z.v x = 0) :
    ∀ x ∈ slab t.side, (cutConfig t B z).v x = 0 := by
  intro x hx
  change SpinGaugeGroup.pos (B.frame⁻¹ x) (z.v (t x)) = 0
  rw [hv _ ⟨x, hx, rfl⟩, map_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
public theorem cut_flat
    (ht : t.Regular) (hw : 1/8 < t.width) (hB : B.Compatible t)
    (hz : ∀ x ∈ core t, B.bundle.SmoothConfigAt 6 z x)
    (hflat : ∀ x ∈ core t, B.bundle.adjointGaugeBundle.curvature z.A x = 0) :
    ∀ x ∈ slab t.side, P0.adjointGaugeBundle.curvatureWithin (cutConfig t B z).A (slab t.side) x = 0 := by
  intro x hx
  have hxd := slab_subset_domain hw hx
  have hxa : t x ∈ core t := ⟨x,hx,rfl⟩
  have hzs := (hz _ hxa).of_le (by decide : (1 : ℕ∞) ≤ 6)
  have hp0 : P0.adjointGaugeBundle.RegularWithin 2 t.domain x := regularWithin_one.push SpinGaugeGroup.adj
  -- Restrict to the slab.
  rw [curvatureWithin_mono_of_mem_nhdsWithin hx (ud_slab _) t.uniqueDiffOnLeaves_domain
    (mem_of_superset self_mem_nhdsWithin (slab_subset_domain hw)) hp0
    ((xw_cutConfig_iff ht hB hxd).mpr hzs).A]

  -- On the tube domain, cut is gauge-change after pulling back.
  let q := B.bundle.adjointGaugeBundle.pull t.embedding
  let A := Connection.pullWithin t.embedding t.domain z.A
  have hb' : B.bundle.adjointGaugeBundle.RegularWithin 2 univ (t x) :=
    ((hB.regular_bundle _).of_le le_top).push SpinGaugeGroup.adj
  have hf := (ht.smoothOn x hxd).of_le (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have hq : q.RegularWithin 2 t.domain x := hb'.pull hf (mapsTo_univ _ _)
  have ha : q.SmoothConnectionWithin 1 A t.domain x :=
    SmoothConnectionWithin.pullWithin hzs.A hxd t.uniqueDiffOnLeaves_domain uniqueDiffOnLeaves_univ hf (mapsTo_univ _ _)
      (hb'.of_le (by decide))
  have hu : q.SmoothBundleMapWithin P0.adjointGaugeBundle 2 (SpinGaugeGroup.adj ∘ B.frame⁻¹) t.domain x :=
    ((hB.smooth_frame x hxd).smoothBundleMapWithin.inv.of_le le_top).push SpinGaugeGroup.adj
  have he : q.curvatureWithin A t.domain x = 0 := by
    unfold q A
    rw [curvatureWithin_pullWithin hxd t.uniqueDiffOnLeaves_domain uniqueDiffOnLeaves_univ hf (mapsTo_univ _ _) hb' hzs.A,
      pullFormWithin, show B.bundle.adjointGaugeBundle.curvatureWithin z.A univ (t x) = 0 from hflat _ hxa]
    exact map_zero (Alternating.pullL _)
  change P0.adjointGaugeBundle.curvatureWithin (q.gaugeWithin P0.adjointGaugeBundle (SpinGaugeGroup.adj ∘ B.frame⁻¹) A t.domain) t.domain x = 0
  rw [curvatureWithin_gaugeWithin hxd t.uniqueDiffOnLeaves_domain hq hp0 ha hu, he]
  exact map_zero (Alternating.mapL _)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
public theorem via_cut
    (ht : t.Regular) (hw : 1/8 < t.width) (hB : B.Compatible t)
    {U : Set X} (hU : IsOpen U) (hcore : core t ⊆ U)
    (hz : ∀ x ∈ core t, B.bundle.SmoothConfigAt 6 z x)
    {g : X → SpinGaugeGroup} (hg : B.bundle.GaugeOn B.bundle 7 g U) :
    GaugeEquivalence t.side (gaugeLocal t B g) (cutConfig t B z)
      (cutConfig t B (B.bundle.act B.bundle g z)) := by
  have mem {p} (hp : p ∈ slab t.side) : t p ∈ U := hcore ⟨p,hp,rfl⟩
  have ha {p} (hp : p ∈ slab t.side) : B.bundle.SmoothBundleMapAt B.bundle 7 g (t p) :=
    hg.smoothBundleMapOn.smoothBundleMapAt (hU.mem_nhds (mem hp))
  have hc {p} (hp : p ∈ slab t.side) : P0.SmoothBundleMapWithin P0 7 (gaugeLocal t B g) t.domain p :=
    smoothBundleMapWithin_one_left.mpr (smoothFrameWithin_one.mpr
      ((smoothWithinAt_cutH_iff ht hB hB _ _ (slab_subset_domain hw hp)).mpr (ha hp)))
  refine ⟨cut_regular ht hw hB hz, ⟨?_, ?_⟩, ?_⟩
  · exact fun p hp => (hc hp).mono (slab_subset_domain hw)
  · exact fun p hp => cutH_rot (B := B) rfl (hg.rotationBundle _ (mem hp))
  · intro p hp
    rw [actWithin_mono hp (ud_slab _) t.uniqueDiffOnLeaves_domain
      (mem_of_superset self_mem_nhdsWithin (slab_subset_domain hw)) ((hc hp).of_le (by decide))]
    exact cutConfig_act ht hB hB (slab_subset_domain hw hp)
      ((ha hp).of_le (by decide)) z

end Yamabe.TorusCap.Boundary.TemporalGauge.Construction

end

end OAI
