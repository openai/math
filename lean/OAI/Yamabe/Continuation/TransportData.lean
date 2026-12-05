module

public import OAI.Yamabe.Continuation.RecoverConnection
public import OAI.Yamabe.Continuation.GaugeConvergence
import OAI.Yamabe.Monopole.ConfigurationJoin

namespace OAI

/-!
# Combined structures

We now specialize to the combined group. The projected group is the rotation group,
the vertex values are positive spinors. We use an arbitrary smooth reference connection
on the projected bundle to make a combined connection for edge transports.
-/

@[expose] public section
noncomputable section

set_option maxSynthPendingDepth 8

open Filter Topology MeasureTheory Set

namespace Yamabe.Continuation.PerturbedEquations.Observations

open Manifolds
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X] [Boundaryless X]

open Monopole

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [CompactSpace X] [Boundaryless X] in
private theorem co_param {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    {P : Bundle X G} {A : Connection X G} {L : Type} [TopologicalSpace L]
    (hP : P.Regular ⊤) (hA : P.SmoothConnection ⊤ A) {U : Set (Param L × X)} (hU : IsOpen U) :
    (P.pull Prod.snd).SmoothConnectionOn ⊤ (fun z => A z.2) U := by
  have he : (Connection.pull Prod.snd A : Connection (Param L × X) G) = fun z => A z.2 := by
    funext z
    rw [Connection.pull, Connection.pullWithin, ← diff, diff_param, show (fun x => (z.1,x).2) = id from rfl,
      diff_id]
    rfl
  rw [← he]
  intro z hz
  have h := Bundle.SmoothConnectionWithin.pullWithin (f := Prod.snd) (hA _) (mem_univ z) uniqueDiffOnLeaves_univ uniqueDiffOnLeaves_univ smoothWithin_snd
    (mapsTo_univ _ _) (hP.of_le le_top _)
  exact h.mono hz (uniqueDiffOnLeaves_of_isOpen hU) uniqueDiffOnLeaves_univ (subset_univ _)
    ((hP.of_le le_top).pull smooth_snd z)

/-- Basis for readings. -/
structure FramedCover (Q : Bundle X SO4) where
  regular_bundle : Q.Regular ⊤
  α : Connection X SO4
  smooth : Q.SmoothConnection ⊤ α
  cover : FiniteChartCover X

namespace FramedCover

variable {Q : Bundle X SO4} (s : FramedCover Q)
variable {B C : Bundle X SpinGaugeGroup} {u v : Configuration X}

def transportData : TransportData X SpinGaugeGroup SO4 Spinor where
  cover := s.cover
  rot := SpinGaugeGroup.rot
  rep := SpinGaugeGroup.pos
  iso g := Isometry.of_dist_eq fun v w => by
    rw [dist_eq_norm, ← map_sub, SpinGaugeGroup.norm_pos, dist_eq_norm]

def out (B : Bundle X SpinGaugeGroup) (u : Configuration X) :
    TransportValues X SpinGaugeGroup Spinor :=
  transportValues B (joinConn s.α u.A) u.v

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [CompactSpace X] [Boundaryless X] in
private theorem co_join {U : Set X} {n : ℕ∞}
    (hB : B.Regular ⊤) (hr : B.rotationBundle = Q)
    (hu : B.SmoothConfig n u) (hU : IsOpen U) :
    B.SmoothConnectionOn n (joinConn s.α u.A) U := by
  have hα : B.rotationBundle.SmoothConnection n s.α := by
    rw [hr]
    exact fun x => Bundle.SmoothConnectionWithin.of_le (s.smooth x) le_top
  have h := (Bundle.smoothConnection_joinConn_iff (hB.of_le le_top)).mpr ⟨hα, hu.A⟩
  exact h.smoothConnectionOn (uniqueDiffOnLeaves_of_isOpen hU) (hB.of_le le_top)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [CompactSpace X] [Boundaryless X] in
theorem continuousTransportAt_out {L : Type} [TopologicalSpace L]
    {d : Configuration (Param L × X)} {n : ℕ∞}
    {U : Set (Param L × X)} {i : Param L} {K : Set X}
    (hB : B.Regular ⊤) (hr : B.rotationBundle = Q)
    (hU : IsOpen U) (hi : ∀ x ∈ K, (i, x) ∈ U)
    (hd : (B.pull Prod.snd).SmoothConfigOn n d U) :
    s.transportData.ContinuousTransportAt B K i (fun l => s.out B (fun x => d (l,x))) := by
  have hα : ((B.pull Prod.snd).rotationBundle).SmoothConnectionOn ⊤ (fun z => s.α z.2) U :=
    co_param (P := B.rotationBundle) (by rw [hr]; exact s.regular_bundle) (by rw [hr]; exact s.smooth) hU
  have hc : (B.pull Prod.snd).SmoothConnectionOn 0 (joinConn (fun z => s.α z.2) d.A) U := by
    exact (Bundle.smoothConnectionOn_joinConn_iff (uniqueDiffOnLeaves_of_isOpen hU)
      ((hB.of_le le_top).pull smooth_snd).regularOn).mpr
      ⟨fun x hx => (hα x hx).of_le bot_le, fun x hx => (hd.A x hx).of_le bot_le⟩
  have h := s.transportData.continuousTransportAt_emit hB hU hi hc (hd.v.of_le bot_le)
  exact h

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [CompactSpace X] [Boundaryless X] in
private theorem gauge_join {g : X → SpinGaugeGroup} {x : X} (u : Configuration X)
    (hr : B.rotationBundle = C.rotationBundle) (hg : B.SmoothBundleMapAt C 1 g x)
    (he : ∀ y, SpinGaugeGroup.rot (g y) = 1) :
    B.gauge C g (joinConn s.α u.A) x =
    joinConn s.α (B.act C g u).A x := by
  exact Bundle.gaugeWithin_joinConn_fixed (mem_univ x) uniqueDiffOnLeaves_univ hr hg
    (.of_forall he) s.α u.A

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [CompactSpace X] [Boundaryless X] in
/-- Agreement after local gauge transformation. -/
theorem agree_out {U K : Set X} {g : X → SpinGaugeGroup} {n : ℕ∞}
    (hB : B.Regular ⊤) (hC : C.Regular ⊤)
    (hr : B.rotationBundle = Q) (hr' : C.rotationBundle = Q)
    (hu : B.SmoothConfig n u)
    (hU : IsOpen U) (hK : K ⊆ U) (hg : B.SmoothBundleMapOn C 1 g U)
    (hrot : ∀ x, SpinGaugeGroup.rot (g x) = 1) (he : EqOn (B.act C g u) v U) :
    s.transportData.Agree K (s.out B u) (s.out C v) := by
  have he' : EqOn (B.gaugeWithin C g (joinConn s.α u.A) U) (joinConn s.α v.A) U := by
    intro x hx
    have hgx := hg.smoothBundleMapAt (hU.mem_nhds hx)
    rw [Bundle.gaugeWithin_mono_of_mem_nhdsWithin hx (uniqueDiffOnLeaves_of_isOpen hU) uniqueDiffOnLeaves_univ univ_mem hgx,
      ← Bundle.gauge, s.gauge_join u (hr.trans hr'.symm) hgx hrot]
    rw [joinConn_apply, joinConn_apply]
    rw [show (B.act C g u).A x = v.A x from congrArg Prod.fst (he hx)]
  unfold out
  exact s.transportData.agree_gauge hB hC hU hK (s.co_join hB hr hu hU) hg he'
    (fun _ hx => congrArg Prod.snd (he hx))
    (fun x _ => hrot x)

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [CompactSpace X] [Boundaryless X] in
private theorem agree_eqOn {U K : Set X} {n : ℕ∞}
    (hB : B.Regular ⊤) (hr : B.rotationBundle = Q)
    (hu : B.SmoothConfig n u)
    (hU : IsOpen U) (hK : K ⊆ U) (he : EqOn u v U) :
    s.transportData.Agree K (s.out B u) (s.out B v) := by
  unfold out
  refine s.transportData.agree_gauge hB hB hU hK (s.co_join hB hr hu hU)
    (g := 1) Bundle.smoothBundleMapOn_one ?_ ?_ (fun _ _ => map_one _)
  · rw [Bundle.gaugeWithin_one]
    intro x hx
    rw [joinConn_apply, joinConn_apply, show u.A x = v.A x from congrArg Prod.fst (he hx)]
  · intro x hx
    simp only [Pi.one_apply, map_one]
    exact congrArg Prod.snd (he hx)

omit [T2Space X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [Boundaryless X] in
/-- Smooth configurations at cost zero are gauge related. -/
theorem separates (hB : B.Regular ⊤) (hC : C.Regular ⊤)
    (hr : B.rotationBundle = Q) (hr' : C.rotationBundle = Q)
    (hu : B.SmoothConfig ⊤ u) (hv : C.SmoothConfig ⊤ v)
    (h : s.transportData.matchingDistance (s.out B u) (s.out C v) = 0) :
    ∃ g, B.Gauge C ⊤ g ∧ B.act C g u = v := by
  have hj (x) := s.co_join hB hr hu isOpen_univ x (mem_univ x)
  have hj' (x) := s.co_join hC hr' hv isOpen_univ x (mem_univ x)
  obtain ⟨g, hg, hrot, he, he'⟩ := TransportData.gauge_of_zero (r := s.transportData) hB hC
    (hr.trans hr'.symm) hj hj' hu.v hv.v h
  refine ⟨g, ⟨hg, hrot⟩, Configuration.ext ?_ (funext he)⟩
  funext x
  have hcx := congrFun he' x
  rw [s.gauge_join u (hr.trans hr'.symm) (hg.of_le le_top x) hrot] at hcx
  rw [joinConn_apply, joinConn_apply] at hcx
  exact ContinuousLinearMap.ext fun y =>
    congrArg Prod.snd (DFunLike.congr_fun hcx y)

omit [LocallyCompactSpace X] [Unparameterized X] [Boundaryless X] in
/-- Costs converge under point-deletion convergence. -/
theorem tendsto_off {I : Type} {l : Filter I}
    {B : I → Bundle X SpinGaugeGroup} {u : I → Configuration X} {D : Set X}
    (hB : ∀ i, (B i).Regular ⊤) (hr : ∀ i, (B i).rotationBundle = Q) (hu : ∀ i, (B i).SmoothConfig ⊤ (u i))
    (hC : C.Regular ⊤) (hr' : C.rotationBundle = Q) (hv : C.SmoothConfig ⊤ v)
    (hD : D.Finite) (h : Compactness.GaugeConvergenceOff l B u C v D)
    (w : TransportValues X SpinGaugeGroup Spinor) :
    Tendsto (fun i => s.transportData.matchingDistance (s.out (B i) (u i)) w) l
      (𝓝 (s.transportData.matchingDistance (s.out C v) w)) := by
  refine TransportData.tendsto_matchingDistance (P := C) (FilterLimit.tendsto_at (l := l)) hD ?_ w
  intro K hK hKD
  obtain ⟨U, V, d, hKU, hU, hmiss, hV, he, hd, hev⟩ := h K hK hKD
  have hi (x) (hx : x ∈ K) : (FilterLimit.limitPoint, x) ∈ V ×ˢ U := ⟨hmiss, hKU hx⟩
  refine ⟨_, s.continuousTransportAt_out hC hr' (hV.prod hU) hi hd,
    s.agree_eqOn hC hr' hv hU hKU he.symm, ?_⟩
  filter_upwards [hev] with i hi
  obtain ⟨g, hg, hrot, he⟩ := hi
  exact s.agree_out (hB i) hC (hr i) hr' (hu i) hU hKU (hg.of_le le_top) hrot he

end FramedCover

end Yamabe.Continuation.PerturbedEquations.Observations

end

end

end OAI
