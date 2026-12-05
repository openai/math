module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence
public import OAI.Yamabe.TorusCap.Boundary.CollarCutDefinitions
public import OAI.Yamabe.TorusCap.Boundary.GaugeTubeDefinitions
import OAI.Yamabe.Manifolds.Bundle.ConfigConvergence
import OAI.Yamabe.TorusCap.Boundary.GaugeTube
import OAI.Yamabe.TorusCap.Boundary.CollarCut
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.FramedBundle.Basic
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

/-! Transport of convergence through a framed tube. -/

public section

set_option autoImplicit false

namespace Yamabe.Manifolds.Bundle

open Monopole Filter Set Topology TorusCap TorusCap.Boundary.Collar

venues X E
variable {I : Type} {l : Filter I}
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup}
  {V : Set X} {z : I → Configuration X} {z₀ : Configuration X}
variable {w : I → Configuration Cyl} {w₀ : Configuration Cyl} {s : Set Cyl}

variable {n : ℕ∞} (ht : t.Regular) (hB : B.Compatible t)
include ht hB

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem uncutH_smoothBundleMapAt (hsd : s ⊆ t.domain) (hV : IsOpen (t.embedding '' s))
    {g : Cyl → SpinGaugeGroup}
    (hg : SmoothOn n g s) {x} (hx : x ∈ t.embedding '' s) :
    B.bundle.SmoothBundleMapAt B.bundle n (uncutH t B B g) x := by
  obtain ⟨p, hp, rfl⟩ := hx
  apply (ha_uncutH_iff ht hB hB n g (hsd hp)).mpr
  refine (hg p hp).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin,
    (ht.smoothOn p (hsd hp)).continuousWithinAt.tendsto (hV.mem_nhds (mem_image_of_mem _ hp))]
  rintro q hq ⟨r,hr,he⟩
  obtain rfl := t.injOn (hsd hr) hq he
  exact hr

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
theorem ConfigConvergesOn.cutConfig (h : B.bundle.ConfigConvergesOn l n z z₀ V)
    (hV : UniqueDiffOnLeaves V) (hs : UniqueDiffOnLeaves s) (hsd : s ⊆ t.domain) (hm : MapsTo t.embedding s V) :
    (1 : Bundle Cyl SpinGaugeGroup).ConfigConvergesOn l n (fun i => TorusCap.Boundary.Collar.cutConfig t B (z i)) (TorusCap.Boundary.Collar.cutConfig t B z₀) s := by
  have hf := ht.smoothOn.mono hsd
  have hfr := hB.smooth_frame.smoothBundleMapOn.inv
  have hc := h.pullWithin hB.regular_bundle.regularOn hV hs hf hm
  have ha := hc.actWithin (hB.regular_bundle.pull_smoothOn hf) regularOn_one hs
    (MapConvergesOn.const ((hfr.mono hsd).of_le le_top))
  have he (z : Configuration X) :
      EqOn (TorusCap.Boundary.Collar.cutConfig t B z)
        ((B.bundle.pull t.embedding).actWithin 1 B.frame⁻¹ (Configuration.pullW t.embedding z s) s) s := by
    intro p hp
    have hpd := hsd hp
    have hnh : t.domain ∈ 𝓝[s] p := mem_of_superset self_mem_nhdsWithin hsd
    symm
    exact (actWithin_mono hp hs t.uniqueDiffOnLeaves_domain hnh ((hfr p hpd).of_le le_top) _).trans <|
      actWithin_inj.mpr (Configuration.pullW_mono hp hs t.uniqueDiffOnLeaves_domain hnh ((ht.smoothOn p hpd).of_le le_top) _)
  exact ha.congr (.of_forall fun _ => he _) (he _)

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
theorem ConfigConvergesOn.uncutConfig
    (h : (1 : Bundle Cyl SpinGaugeGroup).ConfigConvergesOn l n w w₀ s)
    (hs : UniqueDiffOnLeaves s) (hV : IsOpen V) (hVr : V ⊆ t.range) (hm : MapsTo t.inv V s) :
    B.bundle.ConfigConvergesOn l n (fun i => TorusCap.Boundary.Collar.uncutConfig t B (w i)) (TorusCap.Boundary.Collar.uncutConfig t B w₀) V := by
  have hf := ht.smoothOn_inv.mono hVr
  have hc := h.pull regularOn_one hs hV hf hm
  exact without_expected_type hc.act (regular_one.pull_smoothOn hf) hB.regular_bundle.regularOn hV
    (MapConvergesOn.const (((hB.frame_range ht).mono hVr).smoothBundleMapOn.of_le le_top))

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem configConvergesOn_cutConfig_iff (hs : UniqueDiffOnLeaves s) (hsd : s ⊆ t.domain)
    (hV : IsOpen (t.embedding '' s)) :
    (1 : Bundle Cyl SpinGaugeGroup).ConfigConvergesOn l n (fun i => TorusCap.Boundary.Collar.cutConfig t B (z i)) (TorusCap.Boundary.Collar.cutConfig t B z₀) s ↔
    B.bundle.ConfigConvergesOn l n z z₀ (t.embedding '' s) := by
  refine ⟨fun h => ?_, fun h => ConfigConvergesOn.cutConfig ht hB h (uniqueDiffOnLeaves_of_isOpen hV) hs hsd (mapsTo_image _ _)⟩
  have hm : MapsTo t.inv (t.embedding '' s) s := by
    rintro _ ⟨p,hp,rfl⟩
    rwa [t.left_inv (hsd hp)]
  have hsub : t.embedding '' s ⊆ t.range := image_mono hsd
  have he (z : Configuration X) := ((uncutConfig_cutConfig ht hB z).mono hsub).symm
  exact (ConfigConvergesOn.uncutConfig ht hB h hs hV hsub hm).congr (.of_forall fun _ => he _) (he _)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
theorem ConfigConvergesOn.of_cut_act {a : I → Cyl → SpinGaugeGroup}
    (hs : UniqueDiffOnLeaves s) (hsd : s ⊆ t.domain) (hV : IsOpen (t.embedding '' s))
    (ha : ∀ᶠ i in l, SmoothOn 1 (a i) s)
    (h : (1 : Bundle Cyl SpinGaugeGroup).ConfigConvergesOn l n
      (fun i => actWithin 1 1 (a i) (TorusCap.Boundary.Collar.cutConfig t B (z i)) s) w₀ s) :
    B.bundle.ConfigConvergesOn l n
      (fun i => B.bundle.act B.bundle (uncutH t B B (a i)) (z i)) (TorusCap.Boundary.Collar.uncutConfig t B w₀) (t.embedding '' s) := by
  apply (configConvergesOn_cutConfig_iff ht hB hs hsd hV).mp
  refine h.congr ?_ ((cutConfig_uncutConfig ht hB w₀).mono hsd)
  filter_upwards [ha] with i hi
  intro p hp
  have hpd := hsd hp
  have hu := uncutH_smoothBundleMapAt ht hB hsd hV hi (mem_image_of_mem _ hp)
  have hk := (smoothWithinAt_cutH_iff ht hB hB _ _ hpd).mpr hu
  refine (cutConfig_act ht hB hB hpd hu _).trans ?_
  rw [← actWithin_mono hp hs t.uniqueDiffOnLeaves_domain (mem_of_superset self_mem_nhdsWithin hsd)
    (smoothBundleMapWithin_one_left.mpr (smoothFrameWithin_one.mpr hk))]
  apply actWithin_congr hp _ rfl
  exact (eventually_mem_nhdsWithin.mono fun _ hq => cutH_uncutH t B B _ (hsd hq))

end Yamabe.Manifolds.Bundle

end
end OAI
