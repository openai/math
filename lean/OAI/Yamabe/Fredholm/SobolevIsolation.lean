module

public import OAI.Yamabe.Fredholm.RestrictedGaugeGroup
public import OAI.Yamabe.Gauge.MonopoleMap
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Degree.GaugeDegree
import OAI.Yamabe.Gauge.RegularAction
import OAI.Yamabe.Gauge.OrbitSpace
import OAI.Yamabe.Gauge.SequentialCompactness
import OAI.Yamabe.Gauge.PairIndex
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Gauge.SobolevEquation
import OAI.Yamabe.Gauge.FredholmAugmentation
import OAI.Yamabe.Gauge.TransportProperness
import OAI.Yamabe.Gauge.Smoothing
import OAI.Yamabe.Gauge.FamilyRegularity
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Monopole.OperatorNaturality
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Manifolds.Bundle.ConvergentFamilies
import OAI.Yamabe.Manifolds.HalfSpace

namespace OAI

/-!
# Smooth isolated solution sets to Sobolev isolated solution sets: proofs
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Fredholm.SobolevRealization
open Set Filter Topology Manifolds Sobolev Monopole Gauge
open scoped Yamabe.NormedInstances

private theorem subgroup_eq_of_dense {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {H K : OpenSubgroup G} {s : Set G} (hs : Dense s)
    (h : ∀ x ∈ s, x ∈ H ↔ x ∈ K) :
    H = K := by
  apply le_antisymm
  · have hm : (H : Set G) ∩ s ⊆ K := fun x hx => (h x hx.2).mp hx.1
    exact fun x hx => closure_minimal hm K.isClosed (H.isOpen.inter_closure ⟨hx, hs x⟩)
  · have hm : (K : Set G) ∩ s ⊆ H := fun x hx => (h x hx.2).mpr hx.1
    exact fun x hx => closure_minimal hm H.isClosed (K.isOpen.inter_closure ⟨hx, hs x⟩)

private theorem eventually_imp_of_ultra {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [FirstCountableTopology X] [FirstCountableTopology Y]
    {x : X} {y : Y} {P Q : X → Y → Prop}
    (h : ∀ (U : Ultrafilter ℕ) (t : ℕ → X) (u : ℕ → Y), Tendsto t U (𝓝 x) →
      Tendsto u U (𝓝 y) → (∀ᶠ n in (U : Filter ℕ), P (t n) (u n)) →
        (∀ᶠ n in (U : Filter ℕ), Q (t n) (u n))) :
    ∀ᶠ z in 𝓝 (x,y), P z.1 z.2 → Q z.1 z.2 := by
  by_contra! hn
  obtain ⟨z, hz, hz'⟩ := exists_seq_forall_of_frequently hn
  have hU := hz.mono_left (Ultrafilter.of_le _)
  rw [nhds_prod_eq] at hU
  obtain ⟨n, hn⟩ := (h _ _ _ hU.fst hU.snd (Eventually.of_forall fun n => (hz' n).1)).exists
  exact (hz' n).2 hn

venues X E
include E
variable [DimensionLEFour E] [Boundaryless X] [CompactSpace X]

variable {q : Equation X} {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)]
  {S S' : GaugeCondition X} {W W' : Configuration X → Prop}
  {c c' : Configuration X} {x : ConfigurationSpace B (gaugeOrder+1)}

omit [DimensionLEFour E] [Boundaryless X] [CompactSpace X] [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
public theorem _root_.OAI.Yamabe.Fredholm.SolutionSet.act {B' : Bundle X SpinGaugeGroup} [Fact (B'.Regular ⊤)] {u : X → SpinGaugeGroup}
    (hq : q.RegularBackground B.rotationBundle) (hrot : B.rotationBundle = B'.rotationBundle) (hu : B.Gauge B' ⊤ u) (hc : SolutionSet q B c) :
    SolutionSet q B' (B.act B' u c) := by
  have hB : B.Regular ⊤ := Fact.out
  have hB' : B'.Regular ⊤ := Fact.out
  refine ⟨hc.1.act hB hB' hu.1, ?_⟩
  rw [Equation.operator_act hq (hB.of_le le_top) (hB'.of_le le_top) (hu.1.of_le le_top)
    hrot hu.2 (hc.1.of_le le_top), hc.2, Output.act_zero]

/-! ## Sobolev gauge subgroup -/

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem gauge_one (g : SobolevGaugeGroup B (gaugeOrder+2)) : B.Gauge B 1 g.val :=
  ⟨g.hSm (k := 1) (by unfold gaugeOrder; omega), g.rot⟩

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem dense_gauge (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] :
    Dense {g : SobolevGaugeGroup B (gaugeOrder+2) | B.Gauge B ⊤ g.val} :=
  (SobolevGaugeGroup.dense_smooth B (gaugeOrder+2)).mono fun g hg => ⟨hg, g.rot⟩

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem _root_.OAI.Yamabe.Fredholm.mem_cutSubgroup (hS : IsOpenGaugeCondition B S)
    (g : SobolevGaugeGroup B (gaugeOrder+2)) :
    g ∈ cutSubgroup B S ↔ g.val ∈ S := by
  have cont (u : SobolevGaugeGroup B (gaugeOrder+2)) : B.Gauge B 0 u.val :=
    (gauge_one u).of_le bot_le
  let D : Subgroup (SobolevGaugeGroup B (gaugeOrder+2)) :=
    { carrier := {u | u.val ∈ S}
      one_mem' := hS.one
      mul_mem' := fun {u v} => hS.mul (cont u) (cont v)
      inv_mem' := fun {u} => hS.inv (cont u) }
  obtain ⟨U, hU, h⟩ := hS.nhds
  have hD : (D : Set (SobolevGaugeGroup B (gaugeOrder+2))) ∈ 𝓝 1 :=
    (SobolevGaugeGroup.eventually_forall_mem B (gaugeOrder+2) U hU).mono fun u hu => h (cont u) hu
  have ex : ∃ H : OpenSubgroup (SobolevGaugeGroup B (gaugeOrder+2)),
      ∀ u : SobolevGaugeGroup B (gaugeOrder+2), u ∈ H ↔ u.val ∈ S :=
    ⟨⟨D, D.isOpen_of_mem_nhds hD⟩, fun _ => Iff.rfl⟩
  exact Classical.epsilon_spec ex g

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem _root_.OAI.Yamabe.Fredholm.dense_cutSubgroup (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
    (S : GaugeCondition X) :
    Dense {g : cutSubgroup B S | B.Gauge B ⊤ g.val.val} :=
  (dense_gauge B).preimage (cutSubgroup B S).isOpen.isOpenMap_subtype_val

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem _root_.OAI.Yamabe.Fredholm.cutSubgroup_congr (hS : IsOpenGaugeCondition B S) (hS' : IsOpenGaugeCondition B S')
    (h : ∀ g, B.Gauge B ⊤ g → (g ∈ S ↔ g ∈ S')) :
    cutSubgroup B S = cutSubgroup B S' :=
  subgroup_eq_of_dense (dense_gauge B) fun u hu =>
    (mem_cutSubgroup hS u).trans ((h _ hu).trans (mem_cutSubgroup hS' u).symm)

/-! ## Degree problem and index -/

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem _root_.OAI.Yamabe.Fredholm.lin_cut (q : Equation X) (S : GaugeCondition X)
    (x : ConfigurationSpace B (gaugeOrder+1)) :
    Degree.linearization (cutConfigurationAction B S) (monopoleMap B q gaugeOrder) x =
      Degree.linearization (configurationAction B (gaugeOrder+1)) (monopoleMap B q gaugeOrder) x :=
  rfl

omit [MeasurableSpace X] [BorelSpace X] in
public theorem _root_.OAI.Yamabe.Fredholm.monopoleMap_fredholm (hq : q.RegularBackground B.rotationBundle) :
    Degree.FredholmEquation (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder)
      (Degree.linearization (configurationAction B (gaugeOrder+1)) (monopoleMap B q gaugeOrder) 0).index := by
  -- The augmented principal pair at a fixed smooth reference is Fredholm.
  -- All linearizations are compact perturbations of this one pair.
  let A := (referenceConfig B).A
  have hA : B.adjointGaugeBundle.SmoothConnection ⊤ A := (xSm_referenceConfig B).A
  have hθ : B.rotationBundle.SmoothSolder ⊤ q.solderForm := fun x => hq.solder x (mem_univ x)
  have hp := principalPair_good (m := gaugeOrder) hθ hA
  refine ⟨configurationAction_good .., outputRepresentation_good B gaugeOrder, Q_act B _ hq, contDiff_Q B _ hq, ?_, ?_⟩
  · exact fun x => (near_principalPair hA hq x).symm.fredholm hp
  · intro x
    exact ((near_principalPair hA hq x).symm.index_eq hp).symm.trans
      ((near_principalPair hA hq 0).symm.index_eq hp)

omit [MeasurableSpace X] [BorelSpace X] in
theorem cutConfigurationAction_good (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
    (S : GaugeCondition X) :
    (cutConfigurationAction B S).Regular := by
  refine (configurationAction_good B (gaugeOrder+1)).pull _ (cutSubgroup B S).isClosed.isClosedEmbedding_subtypeVal ?_
  rw [OpenSubgroup.dLie_inclG]
  exact ⟨.id .., rfl⟩

omit [MeasurableSpace X] [BorelSpace X] in
public theorem _root_.OAI.Yamabe.Fredholm.restricted_monopoleMap_fredholm (hq : q.RegularBackground B.rotationBundle)
    (S : GaugeCondition X) :
    Degree.FredholmEquation (cutConfigurationAction B S) (cutOutputRepresentation B S) (monopoleMap B q gaugeOrder)
      (Degree.linearization (configurationAction B (gaugeOrder+1)) (monopoleMap B q gaugeOrder) 0).index := by
  have r := monopoleMap_fredholm hq
  exact
    { aGood := cutConfigurationAction_good B S
      bGood := r.bGood.pull _
      equiv := fun g x => r.equiv g.val x
      sm := r.sm
      fredholm := r.fredholm
      index := r.index }

omit [MeasurableSpace X] [BorelSpace X] in
theorem root_act (hq : q.RegularBackground B.rotationBundle)
    (g : SobolevGaugeGroup B (gaugeOrder+2)) (hx : monopoleMap B q gaugeOrder x = 0) :
    monopoleMap B q gaugeOrder ((configurationAction B (gaugeOrder+1)).act g x) = 0 := by
  rw [(monopoleMap_fredholm hq).equiv, hx, map_zero]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem root_iff (hq : q.RegularBackground B.rotationBundle) :
    monopoleMap B q gaugeOrder x = 0 ↔ q.operator B (configuration x) = 0 :=
  Q_eq_zero_iff B _ hq x

/-! ## Saturated set -/

section

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X]

public theorem _root_.OAI.Yamabe.Fredholm.mem_sobolevLocus_toConfigurationSpace (hc : SolutionSet q B c) (hw : W c) :
    toConfigurationSpace B (gaugeOrder+1) c ∈ sobolevLocus q B S W :=
  ⟨c, hc, hw, 1, ((cutConfigurationAction B S).one_act _).symm⟩

public theorem _root_.OAI.Yamabe.Fredholm.stable_sobolevLocus (q : Equation X) (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)]
    (S : GaugeCondition X) (W : Configuration X → Prop) :
    (cutConfigurationAction B S).Stable (sobolevLocus q B S W) := by
  rintro g _ ⟨c, hc, hw, g', rfl⟩
  exact ⟨c, hc, hw, g * g', ((cutConfigurationAction B S).mul_act ..).symm⟩

public theorem _root_.OAI.Yamabe.Fredholm.sobolevLocus_mono (h : ∀ c, SolutionSet q B c → W c → W' c) :
    sobolevLocus q B S W ⊆ sobolevLocus q B S W' := by
  rintro _ ⟨c, hc, hw, ha⟩
  exact ⟨c, hc, h c hc hw, ha⟩

public theorem _root_.OAI.Yamabe.Fredholm.sobolevLocus_congr (h : ∀ c, SolutionSet q B c → (W c ↔ W' c)) :
    sobolevLocus q B S W = sobolevLocus q B S W' :=
  Subset.antisymm (sobolevLocus_mono fun c hc => (h c hc).mp)
    (sobolevLocus_mono fun c hc => (h c hc).mpr)

public theorem _root_.OAI.Yamabe.Fredholm.sobolevLocus_empty (h : ∀ c, SolutionSet q B c → ¬ W c) :
    sobolevLocus q B S W = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨c, hc, hw, -⟩
  exact h c hc hw

public theorem _root_.OAI.Yamabe.Fredholm.sobolevLocus_iUnion {ι : Type*} (V : ι → Configuration X → Prop)
    (h : ∀ c, SolutionSet q B c → (W c ↔ ∃ i, V i c)) :
    sobolevLocus q B S W = ⋃ i, sobolevLocus q B S (V i) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨c, hc, hw, ha⟩
    obtain ⟨i, hi⟩ := (h c hc).mp hw
    exact ⟨i, c, hc, hi, ha⟩
  · rintro ⟨i, c, hc, hi, ha⟩
    exact ⟨c, hc, (h c hc).mpr ⟨i, hi⟩, ha⟩

theorem mem_sobolevLocus (hc : SolutionSet q B (configuration x)) (hw : W (configuration x)) :
    x ∈ sobolevLocus q B S W := by
  have ht := mem_sobolevLocus_toConfigurationSpace (S := S) hc hw
  rwa [toConfigurationSpace_cfg] at ht

theorem rep (hc : B.SmoothConfig ⊤ c) : configuration (toConfigurationSpace B (gaugeOrder+1) c) = c :=
  config_toConfigurationSpace (sobolevConfig_of_xSm hc)

theorem root_rep (hq : q.RegularBackground B.rotationBundle) (hc : SolutionSet q B c) :
    monopoleMap B q gaugeOrder (toConfigurationSpace B (gaugeOrder+1) c) = 0 := by
  rw [root_iff hq, rep hc.1]
  exact hc.2

end

omit [MeasurableSpace X] [BorelSpace X] in
public theorem _root_.OAI.Yamabe.Fredholm.Q_eq_zero_of_mem_sobolevLocus (hq : q.RegularBackground B.rotationBundle)
    (hx : x ∈ sobolevLocus q B S W) :
    monopoleMap B q gaugeOrder x = 0 := by
  rcases hx with ⟨c, hc, -, g, rfl⟩
  exact root_act hq g.val (root_rep hq hc)

omit [MeasurableSpace X] [BorelSpace X] in
public theorem _root_.OAI.Yamabe.Fredholm.sobolevLocus_true (hq : q.RegularBackground B.rotationBundle) (S : GaugeCondition X) :
    sobolevLocus q B S (fun _ => True) = {x | monopoleMap B q gaugeOrder x = 0} := by
  ext x
  change x ∈ _ ↔ monopoleMap B q gaugeOrder x = 0
  refine ⟨Q_eq_zero_of_mem_sobolevLocus hq, fun hx => ?_⟩
  -- A small (thus cut) gauge makes x smooth.
  obtain ⟨g, hg, hmem⟩ := ((smooth_of_zero hq hx).and_eventually
    (eventually_mem_set.mpr ((cutSubgroup B S).isOpen.mem_nhds (one_mem _)))).exists
  apply ((stable_sobolevLocus q B S _).mem_iff ⟨g, hmem⟩ x).mp
  exact mem_sobolevLocus ⟨hg, (root_iff hq).mp (root_act hq g hx)⟩ trivial

/-! ## Orbit and stabilizer transfer

Between smooth configurations, a Sobolev gauge transformation is smooth.
This ensures detecting isolated solution set membership and freeness needs no more than smooth tests.
-/

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem action_iff (hc : B.SmoothConfig ⊤ c) (hc' : B.SmoothConfig ⊤ c') (g : cutSubgroup B S) :
    (cutConfigurationAction B S).act g (toConfigurationSpace B (gaugeOrder+1) c) = toConfigurationSpace B (gaugeOrder+1) c' ↔
      B.act B g.val.val c = c' := by
  change (configurationAction B (gaugeOrder+1)).act g.val _ = _ ↔ _
  rw [← config_injective.eq_iff, config_configurationAction_act, rep hc, rep hc']

omit [MeasurableSpace X] [BorelSpace X] in
theorem transporter (hc : B.SmoothConfig ⊤ c) (hc' : B.SmoothConfig ⊤ c')
    {g : SobolevGaugeGroup B (gaugeOrder+2)}
    (he : B.act B g.val c = c') : B.Gauge B ⊤ g.val :=
  ⟨smooth_transport hc hc' (gauge_one g).1 (gauge_one g).2 he, (gauge_one g).2⟩

omit [MeasurableSpace X] [BorelSpace X] in
public theorem _root_.OAI.Yamabe.Fredholm.cutConfigurationAction_orbit_iff (hS : IsOpenGaugeCondition B S)
    (hc : B.SmoothConfig ⊤ c) (hc' : B.SmoothConfig ⊤ c') :
    (∃ g, (cutConfigurationAction B S).act g (toConfigurationSpace B (gaugeOrder+1) c) = toConfigurationSpace B (gaugeOrder+1) c') ↔
      ∃ u, B.Gauge B ⊤ u ∧ u ∈ S ∧ B.act B u c = c' := by
  constructor
  · rintro ⟨g, hg⟩
    have he := (action_iff hc hc' g).mp hg
    exact ⟨_, transporter hc hc' he, (mem_cutSubgroup hS _).mp g.property, he⟩
  · rintro ⟨u, hu, hmem, he⟩
    obtain ⟨g, rfl⟩ : ∃ g : SobolevGaugeGroup B (gaugeOrder+2), g.val = u :=
      ⟨⟨u, SobolevGaugeGroup.sobolevGauge_of_smooth B (gaugeOrder+2) hu.2 (hu.1.of_le le_top)⟩, rfl⟩
    exact ⟨⟨g, (mem_cutSubgroup hS g).mpr hmem⟩, (action_iff hc hc' _).mpr he⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem free_sobolevLocus (hS : IsOpenGaugeCondition B S) (h : IsolatedLocus q B S W)
    (hx : x ∈ sobolevLocus q B S W) :
    (cutConfigurationAction B S).Free x := by
  rcases hx with ⟨c, hc, hw, g₀, rfl⟩
  rw [AffineAction.free_act]
  intro g hg
  have he := (action_iff hc.1 hc.1 g).mp hg
  have hval := IsolatedLocus.isFree h hc hw (transporter hc.1 hc.1 he)
    ((mem_cutSubgroup hS _).mp g.property) he
  exact Subtype.ext (SobolevGaugeGroup.val_injective hval)

omit [MeasurableSpace X] [BorelSpace X] in
theorem mem_of_saturated (hS : IsOpenGaugeCondition B S) (h : Stable q B S W)
    (hc : SolutionSet q B c) (hmem : toConfigurationSpace B (gaugeOrder+1) c ∈ sobolevLocus q B S W) : W c := by
  rcases hmem with ⟨c', hc', hw, g, hg⟩
  obtain ⟨u, hu, hm, rfl⟩ := (cutConfigurationAction_orbit_iff hS hc'.1 hc.1).mp ⟨g, hg.symm⟩
  exact h hc' hw hu hm hc

omit [MeasurableSpace X] [BorelSpace X] in
public theorem _root_.OAI.Yamabe.Fredholm.mem_sobolevLocus_iff (hq : q.RegularBackground B.rotationBundle)
    (hS : IsOpenGaugeCondition B S) (h : Stable q B S W)
    (hx : B.SmoothConfig ⊤ (configuration x)) :
    x ∈ sobolevLocus q B S W ↔ SolutionSet q B (configuration x) ∧ W (configuration x) := by
  refine ⟨fun hm => ?_, fun h => mem_sobolevLocus h.1 h.2⟩
  have hc : SolutionSet q B (configuration x) := ⟨hx, (root_iff hq).mp (Q_eq_zero_of_mem_sobolevLocus hq hm)⟩
  exact ⟨hc, mem_of_saturated hS h hc (by rwa [toConfigurationSpace_cfg])⟩

omit [MeasurableSpace X] [BorelSpace X] in
public theorem _root_.OAI.Yamabe.Fredholm.sobolevLocus_disjoint (hS : IsOpenGaugeCondition B S) (h : Stable q B S W)
    (hd : ∀ c, SolutionSet q B c → W c → ¬ W' c) :
    Disjoint (sobolevLocus q B S W) (sobolevLocus q B S W') := by
  rw [Set.disjoint_left]
  rintro _ hmem ⟨c, hc, hw, g, rfl⟩
  have ht := ((stable_sobolevLocus q B S W).mem_iff g _).mp hmem
  exact hd c hc (mem_of_saturated hS h hc ht) hw

/-! ## Comparing topologies on solutions -/

section Family
variable {P : Type} [TopologicalSpace P] [Space P] [FirstCountableTopology P]
  {f : P → Equation X} {s : Set P} {V : P → Configuration X → Prop}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [DimensionLEFour E] [Boundaryless X] [CompactSpace X]
    [FirstCountableTopology P] in
theorem slice (hf : Equation.RegularFamily B.rotationBundle f) (p : P) :
    (f p).RegularBackground B.rotationBundle :=
  hf.apply p (Fact.out : B.Regular ⊤).rotationBundle

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem tendsto_of_zConv (U : Ultrafilter ℕ) {z : ℕ → Configuration X}
    (ht : B.ConfigConverges U ⊤ z c) :
    Tendsto (fun n => toConfigurationSpace B (gaugeOrder+1) (z n)) U (𝓝 (toConfigurationSpace B (gaugeOrder+1) c)) :=
  tendsto_toConfigurationSpace Fact.out _ (Bundle.configConverges_iff_configFamilyAt.mp ht)

omit [MeasurableSpace X] [BorelSpace X] in
theorem upper (hf : Equation.RegularFamily B.rotationBundle f) (hS : IsOpenGaugeCondition B S)
    (h : IsolatedFamily f s B S V) (p : s) :
    Degree.UpperCompact (fun t : s => (cutConfigurationAction B S).orbitProjection '' sobolevLocus (f t) B S (V t)) p := by
  have := (cutConfigurationAction_good B S).metrizableSpace
  rw [Degree.upperCompact_iff_ultraSeq]
  intro U t z ht hz
  -- Choose smooth representatives.
  have : ∀ᶠ n in (U : Filter ℕ), ∃ c, SolutionSet (f (t n)) B c ∧ V (t n) c ∧
      (cutConfigurationAction B S).orbitProjection (toConfigurationSpace B (gaugeOrder+1) c) = z n := by
    filter_upwards [hz] with n hn
    rcases hn with ⟨_, ⟨c, hc, hw, g, rfl⟩, he⟩
    exact ⟨c, hc, hw, ((cutConfigurationAction B S).q_act ..).symm.trans he⟩
  obtain ⟨c, hc⟩ := Filter.skolem.mp this
  -- Smooth compactness gives representatives converging smoothly.
  obtain ⟨c', u, hc', hw', hu, hlim⟩ := h.compact U (c := c) p.property
    ((continuous_subtype_val.tendsto _).comp ht)
    (hc.mono fun n hn => ⟨(t n).property, hn.1, hn.2.1⟩)
  refine ⟨_, mem_image_of_mem _ (mem_sobolevLocus_toConfigurationSpace hc' hw'), ?_⟩
  -- Hence convergence in the Sobolev quotient.
  refine (((cutConfigurationAction B S).continuous_q.tendsto _).comp (tendsto_of_zConv U hlim)).congr' ?_
  filter_upwards [hc, hu] with n hn hu
  have ha := SolutionSet.act (slice hf (t n)) rfl hu.1 hn.1
  exact ((cutConfigurationAction B S).q_eq_q.mpr ((cutConfigurationAction_orbit_iff hS hn.1.1 ha.1).mpr
    ⟨u n, hu.1, hu.2, rfl⟩)).symm.trans hn.2.2

omit [MeasurableSpace X] [BorelSpace X] in
theorem iso_rep (hf : Equation.RegularFamily B.rotationBundle f) (h : IsolatedFamily f s B S V)
    (p : s) (hc : SolutionSet (f p) B c) (hw : V p c) :
    ∀ᶠ z : s × ConfigurationSpace B (gaugeOrder+1) in 𝓝 (p, toConfigurationSpace B (gaugeOrder+1) c),
      monopoleMap B (f z.1) gaugeOrder z.2 = 0 → z.2 ∈ sobolevLocus (f z.1) B S (V z.1) := by
  apply eventually_imp_of_ultra
    (P := fun (t : s) x => monopoleMap B (f t) gaugeOrder x = 0)
    (Q := fun (t : s) x => x ∈ sobolevLocus (f t) B S (V t))
  intro U t x ht hx hq
  have ht' : Tendsto (fun n => (t n).val) U (𝓝 p.val) :=
    (continuous_subtype_val.tendsto _).comp ht
  -- Smooth convergence after a small gauge.
  have hs : B.SmoothConfig ⊤ (configuration (toConfigurationSpace B (gaugeOrder+1) c)) := (rep hc.1).symm ▸ hc.1
  obtain ⟨g, hg, hs', hlim⟩ :=
    converge_smooth hf ht' hs (root_rep (slice hf p) hc) hq hx
  let y := fun n => (configurationAction B (gaugeOrder+1)).act (g n) (x n)
  have hz : B.ConfigConverges U ⊤ (fun n => configuration (y n)) c := by
    rw [← rep hc.1]
    exact Bundle.configConverges_iff_configFamilyAt.mpr
      (xfamA_top_of_tendsto Fact.out hs' hs gaugeOrder hlim)
  -- Apply smooth isolation to the regauged solutions.
  have hy : ∀ᶠ n in (U : Filter ℕ), SolutionSet (f (t n)) B (configuration (y n)) := by
    filter_upwards [hq, hs'] with n hn hs
    exact ⟨hs, (root_iff (slice hf _)).mp (root_act (slice hf _) _ hn)⟩
  have hw' := h.isolated U p.property ht'
    (hy.mono fun n hn => ⟨(t n).property, hn⟩) hc hw hz
  have hg' : ∀ᶠ n in (U : Filter ℕ), g n ∈ cutSubgroup B S :=
    hg.eventually_mem ((cutSubgroup B S).isOpen.mem_nhds (one_mem _))
  filter_upwards [hy, hw', hg'] with n hn hw hm
  exact ((stable_sobolevLocus _ B S _).mem_iff ⟨g n, hm⟩ (x n)).mp (mem_sobolevLocus hn hw)

omit [MeasurableSpace X] [BorelSpace X] in
theorem iso (hf : Equation.RegularFamily B.rotationBundle f) (h : IsolatedFamily f s B S V)
    (p : s) (hx : x ∈ sobolevLocus (f p) B S (V p)) :
    ∀ᶠ z : s × ConfigurationSpace B (gaugeOrder+1) in 𝓝 (p, x),
      monopoleMap B (f z.1) gaugeOrder z.2 = 0 → z.2 ∈ sobolevLocus (f z.1) B S (V z.1) := by
  -- Translate from a smooth representative.
  obtain ⟨c, hc, hw, g, he⟩ := hx
  let a (z : s × ConfigurationSpace B (gaugeOrder+1)) := (z.1, (cutConfigurationAction B S).act g⁻¹ z.2)
  have hcont : Continuous a :=
    continuous_fst.prodMk (((cutConfigurationAction B S).continuous_act_const g⁻¹).comp continuous_snd)
  have ha : a (p, x) = (p, toConfigurationSpace B (gaugeOrder+1) c) :=
    Prod.ext rfl (he.symm ▸ (cutConfigurationAction B S).inv_act_act g _)
  have ht := hcont.tendsto (p, x)
  rw [ha] at ht
  filter_upwards [ht.eventually (iso_rep hf h p hc hw)] with z hz
  intro hq
  exact ((stable_sobolevLocus _ B S _).mem_iff g⁻¹ z.2).mp
    (hz (root_act (slice hf _) (g⁻¹).val hq))

end Family

omit [MeasurableSpace X] [BorelSpace X] in
/-- Family version including upper semicontinuity of the isolated solution set. -/
public theorem _root_.OAI.Yamabe.Fredholm.IsolatedFamily.sobolev_isolatedFamily
    {P : Type} [TopologicalSpace P] [Space P] [FirstCountableTopology P]
    {f : P → Equation X} {s : Set P} {V : P → Configuration X → Prop}
    (hf : Equation.RegularFamily B.rotationBundle f) (hS : IsOpenGaugeCondition B S) (h : IsolatedFamily f s B S V)
    (p : s) :
    Degree.IsolatedFamilyAt (cutConfigurationAction B S)
      (fun t : s => monopoleMap B (f t) gaugeOrder) (fun t : s => sobolevLocus (f t) B S (V t)) p := by
  have hc := upper hf hS h p
  exact
    { stable := stable_sobolevLocus _ B S _
      zero := fun _ hx => Q_eq_zero_of_mem_sobolevLocus (slice hf _) hx
      free := fun _ hx => free_sobolevLocus hS (h.isolatedLocus p.property) hx
      compact := hc.1
      isolated := fun _ hx => (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (iso hf h p hx)
      isol_joint := fun _ hx => iso hf h p hx
      upper := hc }

omit [MeasurableSpace X] [BorelSpace X] in
/-- A smooth isolated solution set qualifies for the Fredholm degree theory. -/
public theorem _root_.OAI.Yamabe.Fredholm.IsolatedLocus.sobolev_isolatedLocus (hq : q.RegularBackground B.rotationBundle)
    (hS : IsOpenGaugeCondition B S) (h : IsolatedLocus q B S W) :
    Degree.IsolatedLocus (cutConfigurationAction B S) (monopoleMap B q gaugeOrder) (sobolevLocus q B S W) := by
  have hf : Equation.RegularFamily B.rotationBundle (fun _ : ℝ => q) := hq.regularFamily_aux (Fact.out : B.Regular ⊤).rotationBundle
  have hi : IsolatedFamily (fun _ : ℝ => q) univ B S (fun _ => W) :=
    IsolatedFamily.comp h (f := fun _ => ()) continuous_const (fun _ _ => mem_univ _)
  exact (IsolatedFamily.sobolev_isolatedFamily hf hS hi ⟨0, mem_univ _⟩).toIsolatedLocus

end Yamabe.Fredholm.SobolevRealization

end

end OAI
