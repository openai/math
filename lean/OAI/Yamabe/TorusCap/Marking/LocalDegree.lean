module

public import OAI.Yamabe.TorusCap.Marking.Marker
public import OAI.Yamabe.Fredholm.IsolatedSolutions
public import OAI.Yamabe.Monopole.BackgroundDefs
public import OAI.Yamabe.Monopole.TorusCentralizers
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.TorusCap.Marking.RestrictionRules
import OAI.Yamabe.TorusCap.DiskBundle.Space
import OAI.Yamabe.TorusCap.Marking.LabelBasic
import OAI.Yamabe.Fredholm.RestrictedGaugeGroup
import OAI.Yamabe.Gauge.MonopoleMap
import OAI.Yamabe.Monopole.FamilyDef
import OAI.Yamabe.Degree.GaugeDegree
import OAI.Yamabe.Fredholm.SobolevIsolation
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.ConfigConvergence
import OAI.Yamabe.Manifolds.Bundle.ConvergentFamilies
import OAI.Yamabe.Monopole.SpinGaugeLie
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Lie.Basic
import OAI.Yamabe.Manifolds.Space.Local

/-!
# Islands selected by marking

* The cut on gauges requiring null homotopy at the cap is an open subgroup.
* For island compactness, we can use a full-gauge limit and correct back
  to this subgroup. The key input (from Label) is control of cap windings,
  using the holonomy window hypothesis.
-/

namespace OAI

namespace Yamabe.TorusCap.Marking.LocalDegree

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Clutching.MarkedFillings Yamabe.Fredholm Filter
open scoped Yamabe.NormedInstances Topology unitInterval
set_option autoImplicit false
set_option maxSynthPendingDepth 8

section Lie

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem eventually_conj [CompactSpace G] [IsTopologicalGroup G] {P : G → Prop}
    (hp : ∀ᶠ g in 𝓝 (1 : G), P g) :
    ∀ᶠ g in 𝓝 (1 : G), ∀ h, P (h * g * h⁻¹) := by
  have c : Continuous (fun p : G × G => p.2 * p.1 * p.2⁻¹) :=
    (continuous_snd.mul continuous_fst).mul continuous_snd.inv
  have ev : ∀ᶠ g in 𝓝 (1 : G), ∀ h ∈ Set.univ, P (h * g * h⁻¹) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro h _
    apply (c.tendsto (1,h)).eventually
    simpa using hp
  simpa using ev

variable [Space G] [LieGroup G]

theorem null_small (D : Type*) [TopologicalSpace D] :
    ∃ U ∈ 𝓝 (1 : G), ∀ f : D → G, Continuous f → (∀ d, f d ∈ U) → HomotopicToOne f := by
  refine ⟨_, ((Lie.smoothAt_log G).eventually.and (Lie.exp_log_ee G) :
    {x | SmoothAt ⊤ (Lie.log G) x ∧ Lie.exp G (Lie.log G x) = x} ∈ _), ?_⟩
  intro f cf h
  have c : Continuous (fun d => Lie.log G (f d)) :=
    continuous_iff_continuousAt.mpr fun d => (h d).1.continuousAt.comp cf.continuousAt
  refine ⟨fun p => Lie.exp G ((1 - p.1.val) • Lie.log G (f p.2)), ?_, ?_, ?_⟩
  · have t : Continuous (fun p : I × D => 1 - p.1.val) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    exact (Lie.smooth_exp G).continuous.comp (t.smul (c.comp continuous_snd))
  · intro d
    simpa using (h d).2
  · intro d
    simp

end Lie

venues X E

section
venues D F

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Model X E] [MeasurableSpace
    X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [RegularModel X ⊤] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Model D F]
    [MeasurableSpace D] [T2Space D] [SecondCountableTopology D] [LocallyCompactSpace D]
    [BorelSpace D] [Unparameterized D] [RegularModel D ⊤] in
public theorem isOpenGaugeCondition_gaugeSubgroup {j : D → X} {r : D → SO4}
    {B : Bundle X SpinGaugeGroup} {v : D → SpinGaugeGroup}
    (hj : Smooth ⊤ j) (hB : B.Regular ⊤) (hv : IsMark j r B v) :
    IsOpenGaugeCondition B (gaugeSubgroup j v) where
  one := by
    change HomotopicToOne (capGauge j v v 1)
    rw [capGauge_one]
    exact HomotopicToOne.one
  mul g h _ _ hg hh := by
    change HomotopicToOne (capGauge j v v _)
    rw [capGauge_mul j v v v]
    exact HomotopicToOne.mul (f := capGauge j v v g) (g := capGauge j v v h) hg hh
  inv g _ hg := by
    change HomotopicToOne (capGauge j v v _)
    rw [capGauge_inv]
    exact HomotopicToOne.inv (f := capGauge j v v g) hg
  nhds := by
    obtain ⟨U, hU, key⟩ := null_small (G := SpinGaugeGroup) D
    refine ⟨{g | ∀ h, h * g * h⁻¹ ∈ U}, eventually_conj (P := (· ∈ U)) hU, ?_⟩
    intro g hg near
    have s := (gauge_capGauge hj hB hB hv hv hg).smoothBundleMap
    exact key _ (Bundle.smoothFrame_one.mp s.smoothFrame).continuous (fun d => near (j d) (v d))

end

variable [CompactSpace X] {p : Slope} {t : TorusAngles} {j : DiskBundle → X} {r : DiskBundle → SO4}
    {B : Bundle X SpinGaugeGroup} {v : DiskBundle → SpinGaugeGroup}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X] in
theorem conv_act {ι : Type} {l : Filter ι}
    {c : ι → Configuration X} {d : Configuration X} {B' : Bundle X SpinGaugeGroup} {g : X → SpinGaugeGroup}
    (hB : B.Regular ⊤) (hB' : B'.Regular ⊤) (hg : B.SmoothBundleMap B' ⊤ g)
    (h : B.ConfigConverges l ⊤ c d) :
    B'.ConfigConverges l ⊤ (fun i => B.act B' g (c i)) (B.act B' g d) :=
  h.act hB hB' (Bundle.MapConvergesOn.const (hg.of_le le_top).smoothBundleMapOn)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X] in
theorem conv_restrict {ι : Type} {l : Filter ι} {c : ι → Configuration X} {d : Configuration X}
    (hj : Smooth ⊤ j) (hB : B.Regular ⊤) (hv : IsMark j r B v)
    (h : B.ConfigConverges l ⊤ c d) :
    Bundle.ConfigConverges 1 l ⊤ (fun i => restriction j B v (c i)) (restriction j B v d) :=
  conv_act (hB.pull hj) Bundle.regular_one hv.sm (h.pull hB hj)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] in
theorem conv_congr {ι : Type} {l : Filter ι} {c c' : ι → Configuration X} {d : Configuration X}
    (h : B.ConfigConverges l ⊤ c d) (e : ∀ᶠ i in l, c' i = c i) :
    B.ConfigConverges l ⊤ c' d :=
  h.congr (e.mono fun _ hi _ _ => congrFun hi _) (fun _ _ => rfl)

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X] in
/-- If a marked sequence has a limit in some gauge, satisfying the window condition,
then adjusting by one fixed gauge, the limit is marked
and the sequence only uses cutoff gauges. -/
theorem reset (U : Ultrafilter ℕ) {c : ℕ → Configuration X} {g : ℕ → X → SpinGaugeGroup}
    {d : Configuration X}
    (hj : Smooth ⊤ j) (hB : B.Regular ⊤) (hv : IsMark j r B v)
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
    (h : ∀ᶠ n in (U : Filter ℕ), B.SmoothConfig ⊤ (c n) ∧ Label.MarkedConfiguration p t (restriction j B v (c n)) ∧
      B.Gauge B ⊤ (g n))
    (hd : B.SmoothConfig ⊤ d) (hw : Label.holonomyPair (restriction j B v d) ∈ Label.window p)
    (lim : B.ConfigConverges U ⊤ (fun n => B.act B (g n) (c n)) d) :
    ∃ k, B.Gauge B ⊤ k ∧
      Label.MarkedConfiguration p t (restriction j B v (B.act B k d)) ∧
      (∀ᶠ n in (U : Filter ℕ), k * g n ∈ gaugeSubgroup j v) := by
  have lim' : Bundle.ConfigConverges 1 U ⊤ (fun n =>
      Bundle.act 1 1 (capGauge j v v (g n)) (restriction j B v (c n))) (restriction j B v d) :=
    conv_congr (conv_restrict hj hB hv lim) (h.mono fun n hn =>
      (restriction_act hj hB hB hv hv (hn.2.2.of_le le_top) _).symm)
  have ev := Label.mark_compact ht U
    (h.mono fun n hn => ⟨xSm_restriction hj hB hv hn.1, hn.2.1,
      gauge_capGauge hj hB hB hv hv hn.2.2⟩)
    (xSm_restriction hj hB hv hd) lim'.configFamilyAt hw
  obtain ⟨i, ⟨-, -, gi⟩, mi, ei⟩ := (h.and ev).exists
  have ginv : B.Gauge B ⊤ (g i)⁻¹ := gi.inv
  refine ⟨(g i)⁻¹, ginv, ?_, ?_⟩
  · rw [restriction_act hj hB hB hv hv (ginv.of_le le_top), capGauge_inv]
    exact mi
  · apply ei.mono
    intro n hn
    change HomotopicToOne (capGauge j v v _)
    rw [capGauge_mul j v v v, capGauge_inv]
    exact hn

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X] in
public theorem islandOn_marked {T : Type} [TopologicalSpace T] {q : T → Equation X}
    {s : Set T} {W : T → Configuration X → Prop}
    (hj : Smooth ⊤ j) (hB : B.Regular ⊤) (hv : IsMark j r B v)
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
    (hq : ∀ a ∈ s, (q a).RegularBackground B.rotationBundle)
    (h : IsolatedFamily q s B Set.univ W)
    (hw : ∀ a ∈ s, ∀ z, SolutionSet (q a) B z → W a z →
      Label.holonomyPair (restriction j B v z) ∈ Label.window p) :
    IsolatedFamily q s B (gaugeSubgroup j v) (fun a => marked p t j B v (W a)) where
  invariant a ha z g hz hm hg cut hact := by
    refine ⟨h.invariant ha hz hm.1 hg trivial hact, ?_⟩
    have g₁ : B.Gauge B 1 g := hg.of_le le_top
    rw [restriction_act hj hB hB hv hv g₁]
    exact (Label.mark_act_null (xSm_restriction hj hB hv (hz.1.of_le le_top))
      (gauge_capGauge hj hB hB hv hv g₁) cut).mpr hm.2
  free _ _ _ ha hz hm hg _ := h.free ha hz hm.1 hg trivial
  compact U _ a c ha htend ev := by
    obtain ⟨d, g, hd, wd, hg, lim⟩ := h.compact U (c := c) ha htend
      (ev.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1⟩)
    obtain ⟨k, hk, mk, cut⟩ := reset U hj hB hv ht
      ((ev.and hg).mono fun _ hn => ⟨hn.1.2.1.1, hn.1.2.2.2, hn.2.1⟩)
      hd.1 (hw _ ha _ hd wd) lim
    have : Fact (B.Regular ⊤) := ⟨hB⟩
    have hsol := SolutionSet.act (hq _ ha) rfl hk hd
    refine ⟨B.act B k d, fun n => k * g n, hsol,
      ⟨h.invariant ha hd wd hk trivial hsol, mk⟩,
      (hg.and cut).mono (fun _ hn => ⟨hk.mul hn.1.1, hn.2⟩), ?_⟩
    have b₁ : B.Regular 1 := hB.of_le le_top
    exact conv_congr (conv_act hB hB hk.smoothBundleMap lim) (hg.mono fun n hn =>
      Bundle.act_mul b₁ b₁ b₁ (hn.1.smoothBundleMap.of_le le_top) (hk.smoothBundleMap.of_le le_top) _)
  isolated U _ _ _ _ ha htend ev hd md lim :=
    (h.isolated U ha htend ev hd md.1 lim).and
      (Label.mark_eventually (conv_restrict hj hB hv lim).configFamilyAt md.2)

end Yamabe.TorusCap.Marking.LocalDegree

end OAI

namespace OAI

public section

namespace Yamabe.TorusCap.Marking

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Clutching.MarkedFillings
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Yamabe.Fredholm

venues X E

section
venues D F

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [MeasurableSpace D] [T2Space D] [SecondCountableTopology D]
    [LocallyCompactSpace D] [BorelSpace D] [Unparameterized D] in
theorem isOpenGaugeCondition_gaugeSubgroup {j : D → X} {r : D → SO4}
    {B : Bundle X SpinGaugeGroup} {v : D → SpinGaugeGroup}
    (hj : Smooth ⊤ j) (hB : B.Regular ⊤) (hv : IsMark j r B v) :
    IsOpenGaugeCondition B (gaugeSubgroup j v) :=
  LocalDegree.isOpenGaugeCondition_gaugeSubgroup hj hB hv

end

variable [CompactSpace X] {p : Slope} {t : TorusAngles} {j : DiskBundle → X} {r : DiskBundle → SO4}
    {B : Bundle X SpinGaugeGroup} {v : DiskBundle → SpinGaugeGroup}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X] in
/-- Over full-gauge islands satisfying the holonomy window hypothesis,
the marked selection is an island modulo the restricted gauge group. -/
theorem islandOn_marked {T : Type} [TopologicalSpace T] {q : T → Equation X}
    {s : Set T} {W : T → Configuration X → Prop}
    (hj : Smooth ⊤ j) (hB : B.Regular ⊤) (hv : IsMark j r B v)
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z)
    (hq : ∀ a ∈ s, (q a).RegularBackground B.rotationBundle)
    (h : IsolatedFamily q s B Set.univ W)
    (hw : ∀ a ∈ s, ∀ z, SolutionSet (q a) B z → W a z →
      Label.holonomyPair (restriction j B v z) ∈ Label.window p) :
    IsolatedFamily q s B (gaugeSubgroup j v) (fun a => marked p t j B v (W a)) :=
  LocalDegree.islandOn_marked hj hB hv ht hq h hw

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [CompactSpace X] in
theorem isolatedLocus_marked {q : Equation X} {W : Configuration X → Prop}
    (hj : Smooth ⊤ j) (hB : B.Regular ⊤) (hv : IsMark j r B v)
    (ht : DiagonalTorus.gauge t.diag ^ p.multiplicity = GaugeGroup.z) (hq : q.RegularBackground B.rotationBundle)
    (h : IsolatedLocus q B Set.univ W)
    (hw : ∀ z, SolutionSet q B z → W z →
      Label.holonomyPair (restriction j B v z) ∈ Label.window p) :
    IsolatedLocus q B (gaugeSubgroup j v) (marked p t j B v W) :=
  islandOn_marked (T := Unit) (q := fun _ => q) (W := fun _ => W)
    hj hB hv ht (fun _ _ => hq) h (fun _ _ => hw)

end Yamabe.TorusCap.Marking

end

end OAI
