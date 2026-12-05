module

public import OAI.Yamabe.Fredholm.ClosedEquations
public import OAI.Yamabe.Degree.AbsoluteCount
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Monopole.Linearization
import OAI.Yamabe.Degree.IsomorphismInvariance
import OAI.Yamabe.Fredholm.RestrictedGaugeGroup
import OAI.Yamabe.Gauge.MonopoleMap
import OAI.Yamabe.Degree.GaugeDegree
import OAI.Yamabe.Fredholm.SobolevIsolation
import OAI.Yamabe.Gauge.Smoothing
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.SobolevEquation
import OAI.Yamabe.Degree.Parameters
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Fredholm.GaugeIsomorphism
import OAI.Yamabe.Fredholm.TwoRegularOrbits

namespace OAI

/-!
# Closed monopole count

Properties of the absolute count of solutions on a closed manifold for a cut
on gauge transformations. `S=univ` for full gauge theory.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Fredholm

open Monopoles
open Set Filter Manifolds Sobolev Gauge Monopole
open scoped Topology Yamabe.NormedInstances

venues X E
variable [DimensionLEFour E] [Boundaryless X] [CompactSpace X]

variable {q : Equation X} {B B' : Bundle X SpinGaugeGroup} {S S' : GaugeCondition X}
    {W W' : Configuration X → Prop}

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
private theorem integrality_iff :
    HasIntegralCount q B S ↔ monopoleIndex q B = 0 ∧
      ∀ h, B.Gauge B ⊤ h → h ∈ S → PreservesOrientation q B h :=
  ⟨fun i => ⟨i.index, i.pos⟩, fun i => ⟨i.1, i.2⟩⟩

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
/-- Compare absolute degrees; only the integral case requires work. -/
private theorem count_compare {q' : Equation X}
    (h : HasIntegralCount q B S ↔ HasIntegralCount q' B' S')
    (e : HasIntegralCount q B S → HasIntegralCount q' B' S' →
      count q B S W = count q' B' S' W') :
    count q B S W = count q' B' S' W' := by
  by_cases i : HasIntegralCount q B S
  · exact e i (h.mp i)
  rw [count_of_not i, count_of_not (h.not.mp i)]

section Sob

variable [hB : Fact (B.Regular ⊤)]

omit [MeasurableSpace X] [BorelSpace X] in
public theorem monopoleMap_index (hq : q.RegularBackground B.rotationBundle) :
    Degree.FredholmEquation
      (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) (monopoleIndex q B) := by
  rw [monopoleIndex, dite_eq_left hB]
  exact monopoleMap_fredholm hq

omit [MeasurableSpace X] [BorelSpace X] in
public theorem restricted_monopoleMap_index (hq : q.RegularBackground B.rotationBundle)
    (S : GaugeCondition X) :
    Degree.FredholmEquation
      (cutConfigurationAction B S) (cutOutputRepresentation B S) (monopoleMap B q gaugeOrder) (monopoleIndex q B) := by
  rw [monopoleIndex, dite_eq_left hB]
  exact restricted_monopoleMap_fredholm hq S

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
private theorem preservesOrientation_iff (g : X → SpinGaugeGroup) :
    PreservesOrientation q B g ↔ ∀ h : SobolevGaugeGroup B (gaugeOrder+2), h.val = g →
      Degree.PreservesOrientation (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) h := by
  rw [PreservesOrientation, dite_eq_left hB]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem preservesOrientation_iff_monopoleMap (g : SobolevGaugeGroup B (gaugeOrder+2)) :
    PreservesOrientation q B g.val ↔
      Degree.PreservesOrientation (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) g := by
  rw [preservesOrientation_iff]
  exact ⟨fun hp => hp g rfl, fun hp h he => (SobolevGaugeGroup.val_injective he).symm ▸ hp⟩

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem preservesOrientation_iff_raw (_hq : q.RegularBackground B.rotationBundle)
    (g : cutSubgroup B S) :
    PreservesOrientation q B g.val.val ↔
      Degree.PreservesOrientation (cutConfigurationAction B S) (cutOutputRepresentation B S) (monopoleMap B q gaugeOrder) g := by
  rw [preservesOrientation_iff_monopoleMap]
  rfl

omit [MeasurableSpace X] [BorelSpace X] in
/--
Integrality may equivalently test all Sobolev gauges in the cut. We use
density of smooth gauges and openness of the cut, since the determinant
character is locally constant.
-/
private lemma pos_iff_sobolev (hq : q.RegularBackground B.rotationBundle)
    (hS : IsOpenGaugeCondition B S) :
    (∀ g, B.Gauge B ⊤ g → g ∈ S → PreservesOrientation q B g) ↔
      ∀ g : SobolevGaugeGroup B (gaugeOrder+2), g.val ∈ S →
        Degree.PreservesOrientation (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) g := by
  constructor
  · intro hp
    simp_rw [← mem_cutSubgroup hS]
    refine (SobolevGaugeGroup.dense_smooth B _).induction ?_ ?_
    · intro g hsm hm
      exact (preservesOrientation_iff_monopoleMap g).mp (hp _ ⟨hsm, g.rot⟩ ((mem_cutSubgroup hS _).mp hm))
    · apply isClosed_imp (cutSubgroup B S).isOpen
      simpa using (monopoleMap_index hq).positive_locallyConstant.isClosed_fiber True
  · intro hp g _ hg
    rw [preservesOrientation_iff]
    rintro h rfl
    exact hp h hg

omit [MeasurableSpace X] [BorelSpace X] in
public theorem orientable_of_preservesOrientation (hq : q.RegularBackground B.rotationBundle)
    (hp : ∀ g, B.Gauge B ⊤ g → PreservesOrientation q B g) :
    Degree.Orientable (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) := by
  intro g
  exact (pos_iff_sobolev hq (IsOpenGaugeCondition.univ B)).mp (fun g hg _ => hp g hg) g trivial

omit [MeasurableSpace X] [BorelSpace X] in
private lemma integral_iff_sobolev (hq : q.RegularBackground B.rotationBundle)
    (hS : IsOpenGaugeCondition B S) :
    HasIntegralCount q B S ↔ monopoleIndex q B = 0 ∧
      ∀ g : SobolevGaugeGroup B (gaugeOrder+2), g.val ∈ S →
        Degree.PreservesOrientation (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) g := by
  rw [integrality_iff, pos_iff_sobolev hq hS]

omit [MeasurableSpace X] [BorelSpace X] in
public theorem integrality_iff_monopoleMap (hq : q.RegularBackground B.rotationBundle) :
    HasIntegralCount q B univ ↔
      Degree.FredholmEquation (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) 0 ∧
      Degree.Orientable (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) := by
  rw [integral_iff_sobolev hq (IsOpenGaugeCondition.univ B)]
  constructor
  · rintro ⟨i, hp⟩
    exact ⟨i ▸ monopoleMap_index hq, fun g => hp g trivial⟩
  · rintro ⟨hf, hp⟩
    exact ⟨((monopoleMap_index hq).index 0).symm.trans (hf.index 0), fun g _ => hp g⟩

omit [MeasurableSpace X] [BorelSpace X] in
public theorem integrality_iff_raw (hq : q.RegularBackground B.rotationBundle)
    (hS : IsOpenGaugeCondition B S) :
    HasIntegralCount q B S ↔
      Degree.FredholmEquation (cutConfigurationAction B S) (cutOutputRepresentation B S) (monopoleMap B q gaugeOrder) 0 ∧
      Degree.Orientable (cutConfigurationAction B S) (cutOutputRepresentation B S) (monopoleMap B q gaugeOrder) := by
  rw [integral_iff_sobolev hq hS]
  constructor
  · rintro ⟨i, hp⟩
    refine ⟨?_, fun g => (preservesOrientation_iff_raw hq g).mp ?_⟩
    · rw [← i]
      exact restricted_monopoleMap_index hq _
    rw [preservesOrientation_iff_monopoleMap]
    exact hp g.val ((mem_cutSubgroup hS _).mp g.property)
  · rintro ⟨hf, hp⟩
    refine ⟨((restricted_monopoleMap_index hq S).index 0).symm.trans (hf.index 0), ?_⟩
    intro g hg
    exact (preservesOrientation_iff_monopoleMap g).mp
      ((preservesOrientation_iff_raw hq ⟨g, (mem_cutSubgroup hS _).mpr hg⟩).mpr (hp _))

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem count_eq_raw (hi : HasIntegralCount q B S) :
    count q B S W = Degree.absoluteDegree
      (cutConfigurationAction B S) (cutOutputRepresentation B S) (monopoleMap B q gaugeOrder) (sobolevLocus q B S W) := by
  rw [count, ite_eq_left hi, dite_eq_left hB]

omit [MeasurableSpace X] [BorelSpace X] in
public theorem count?_eq_raw (hq : q.RegularBackground B.rotationBundle)
    (hS : IsOpenGaugeCondition B S) :
    count? q B S W = Degree.absDegree?
      (cutConfigurationAction B S) (cutOutputRepresentation B S) (monopoleMap B q gaugeOrder) (sobolevLocus q B S W) := by
  rw [count?, Degree.absDegree?]
  by_cases i : HasIntegralCount q B S
  · rw [ite_eq_left i, ite_eq_left ((integrality_iff_raw hq hS).mp i), count_eq_raw i]
  · rw [ite_eq_right i, ite_eq_right ((integrality_iff_raw hq hS).not.mp i)]

private def fullIso (B : Bundle X SpinGaugeGroup) [Fact (B.Regular ⊤)] (q : Equation X) :
    Degree.EquationIso (cutConfigurationAction B univ) (cutOutputRepresentation B univ) (monopoleMap B q gaugeOrder)
      (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) where
  groupHom := OpenSubgroup.inclG _
  inverseHom := (SmoothGroupHom.id _).codRestrictOpen _ (fun _ =>
    (mem_cutSubgroup (IsOpenGaugeCondition.univ B) _).mpr trivial)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  domainEquiv := .refl ..
  targetEquiv := .refl ..
  map_action := fun _ _ => rfl
  map_representation := fun _ _ => rfl
  map_f := fun _ => rfl

omit [MeasurableSpace X] [BorelSpace X] in
private theorem restricted_isolatedLocus (hq : q.RegularBackground B.rotationBundle)
    (hS : IsOpenGaugeCondition B S)
    (hI : IsolatedLocus q B S W) :
    Degree.IsolatedLocus (cutConfigurationAction B S) (monopoleMap B q gaugeOrder) (sobolevLocus q B S W) :=
  hI.sobolev_isolatedLocus hq hS

omit [MeasurableSpace X] [BorelSpace X] in
public theorem monopole_isolatedLocus (hq : q.RegularBackground B.rotationBundle)
    (hI : IsolatedLocus q B univ W) :
    Degree.IsolatedLocus (configurationAction B (gaugeOrder+1)) (monopoleMap B q gaugeOrder) (sobolevLocus q B univ W) :=
  ((fullIso B q).isolatedLocus_iff (fun _ => .rfl)).mp
    (restricted_isolatedLocus hq (IsOpenGaugeCondition.univ _) hI)

omit [MeasurableSpace X] [BorelSpace X] in
public theorem count_eq_monopoleMap (hq : q.RegularBackground B.rotationBundle)
    (hi : HasIntegralCount q B univ)
    (hI : IsolatedLocus q B univ W) :
    count q B univ W = Degree.absoluteDegree
      (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder) (sobolevLocus q B univ W) := by
  rw [count_eq_raw hi]
  have hu := IsOpenGaugeCondition.univ B
  obtain ⟨hf, hp⟩ := (integrality_iff_raw hq hu).mp hi
  exact (fullIso B q).absoluteDegree_eq hf ((integrality_iff_monopoleMap hq).mp hi).1
    hp (restricted_isolatedLocus hq hu hI) (fun _ => .rfl)

end Sob

section Homotopy

variable {T : Type} [TopologicalSpace T] [Space T] [FirstCountableTopology T]
    {f : T → Equation X} {s : Set T} {t t' : T} {U : T → Configuration X → Prop}

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] [FirstCountableTopology T] in
private theorem familyC [Fact (B.Regular ⊤)] (hf : Equation.RegularFamily B.rotationBundle f)
    (s : Set T) (t : s) (x : ConfigurationSpace B (gaugeOrder+1)) :
    Degree.SmoothFamilyAt (fun r : s => monopoleMap B (f r) gaugeOrder) t x :=
  Degree.SmoothFamilyAt.comp_param (f := fun r : T => monopoleMap B (f r) gaugeOrder)
    (.of_smooth (smooth_Q B gaugeOrder hf)) continuous_subtype_val.continuousAt

omit [FirstCountableTopology T] [MeasurableSpace X] [BorelSpace X] in
public theorem index_homotopy (hB : B.Regular ⊤) (hf : Equation.RegularFamily B.rotationBundle f)
    (hs : IsPreconnected s) (ht : t ∈ s) (ht' : t' ∈ s) :
    monopoleIndex (f t) B = monopoleIndex (f t') B := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  have h :=
    (Degree.family_global (f := fun r : s => monopoleMap B (f r) gaugeOrder)
      (hc := familyC hf s)
      (hf := fun r => ⟨_, monopoleMap_index (hf.apply r hB.rotationBundle)⟩)
      (p := ⟨t, ht⟩) (q := ⟨t', ht'⟩)).mp (monopoleMap_index (hf.apply _ hB.rotationBundle))
  exact (h.index 0).symm.trans ((monopoleMap_index (hf.apply _ hB.rotationBundle)).index 0)

omit [FirstCountableTopology T] [MeasurableSpace X] [BorelSpace X] in
public theorem preservesOrientation_homotopy (hB : B.Regular ⊤)
    (hf : Equation.RegularFamily B.rotationBundle f)
    (hs : IsPreconnected s) (ht : t ∈ s) (ht' : t' ∈ s) (h : X → SpinGaugeGroup) :
    PreservesOrientation (f t) B h ↔ PreservesOrientation (f t') B h := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  rw [preservesOrientation_iff, preservesOrientation_iff]
  refine forall_congr' fun g => imp_congr_right fun _ => ?_
  exact Degree.family_positive (f := fun r : s => monopoleMap B (f r) gaugeOrder)
    (i := monopoleIndex (f t) B)
    (fun r => (index_homotopy hB hf hs r.property ht) ▸ monopoleMap_index (hf.apply r hB.rotationBundle))
    (familyC hf s) ⟨t, ht⟩ ⟨t', ht'⟩ g

omit [FirstCountableTopology T] [MeasurableSpace X] [BorelSpace X] in
public theorem integrality_homotopy (hB : B.Regular ⊤)
    (hf : Equation.RegularFamily B.rotationBundle f)
    (hs : IsPreconnected s) (ht : t ∈ s) (ht' : t' ∈ s) (S : GaugeCondition X) :
    HasIntegralCount (f t) B S ↔ HasIntegralCount (f t') B S := by
  rw [integrality_iff, integrality_iff]
  simp only [index_homotopy hB hf hs ht ht', preservesOrientation_homotopy hB hf hs ht ht']

omit [MeasurableSpace X] [BorelSpace X] in
public theorem count_homotopy (hB : B.Regular ⊤) (hf : Equation.RegularFamily B.rotationBundle f)
    (hS : IsOpenGaugeCondition B S) (hs : IsPreconnected s) (hI : IsolatedFamily f s B S U)
    (ht : t ∈ s) (ht' : t' ∈ s) :
    count (f t) B S (U t) = count (f t') B S (U t') := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  have : PreconnectedSpace s := Subtype.preconnectedSpace hs
  refine count_compare (integrality_homotopy hB hf hs ht ht' S) fun i i' => ?_
  rw [count_eq_raw i, count_eq_raw i']
  exact Degree.family_absoluteDegree (f := fun r : s => monopoleMap B (f r) gaugeOrder)
    (K := fun r : s => sobolevLocus (f r) B S (U r))
    (fun r => ((integrality_iff_raw (hf.apply _ hB.rotationBundle) hS).mp
      ((integrality_homotopy hB hf hs ht r.property S).mp i)).1)
    (familyC hf s) (hI.sobolev_isolatedFamily hf hS) ⟨t, ht⟩ ⟨t', ht'⟩
    (((integrality_iff_raw (hf.apply _ hB.rotationBundle) hS).mp i).2)

end Homotopy

section Calculation

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem integrality_congr
    (he : ∀ g, B.Gauge B ⊤ g → (g ∈ S ↔ g ∈ S')) :
    HasIntegralCount q B S ↔ HasIntegralCount q B S' := by
  rw [integrality_iff, integrality_iff]
  exact and_congr_right fun _ => forall_congr' fun g =>
    forall_congr' fun hg => imp_congr (he _ hg) .rfl

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem count_congr (he : ∀ z, SolutionSet q B z → (W z ↔ W' z)) (S : GaugeCondition X) :
    count q B S W = count q B S W' := by
  by_cases hB : Fact (B.Regular ⊤)
  · refine count_compare .rfl fun i _ => ?_
    rw [count_eq_raw i, count_eq_raw i]
    rw [sobolevLocus_congr he]
  · simp only [count, dite_eq_right hB]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
public theorem count_congr_cut (hB : B.Regular ⊤) (_hq : q.RegularBackground B.rotationBundle)
    (hS : IsOpenGaugeCondition B S) (hS' : IsOpenGaugeCondition B S')
    (he : ∀ g, B.Gauge B ⊤ g → (g ∈ S ↔ g ∈ S')) (W : Configuration X → Prop) :
    count q B S W = count q B S' W := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  refine count_compare (integrality_congr he) fun i i' => ?_
  rw [count_eq_raw i, count_eq_raw i']
  unfold sobolevLocus cutConfigurationAction cutOutputRepresentation
  rw [cutSubgroup_congr hS hS' he]

omit [MeasurableSpace X] [BorelSpace X] in
public theorem count_empty (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hS : IsOpenGaugeCondition B S)
    (he : ∀ z, SolutionSet q B z → ¬ W z) :
    count q B S W = 0 := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  by_cases i : HasIntegralCount q B S
  · rw [count_eq_raw i, sobolevLocus_empty he]
    obtain ⟨hf, hp⟩ := (integrality_iff_raw hq hS).mp i
    exact hf.absoluteDegree_empty hp
  exact count_of_not i

omit [MeasurableSpace X] [BorelSpace X] in
public theorem count_one_piece (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hS : IsOpenGaugeCondition B S)
    (hI : IsolatedLocus q B S W)
    {ι : Type*} (U : ι → Configuration X → Prop) (hu : ∀ i, IsolatedLocus q B S (U i))
    (hd : ∀ z, SolutionSet q B z → ∀ i j, U i z → U j z → i = j)
    (he : ∀ z, SolutionSet q B z → (W z ↔ ∃ i, U i z))
    (i : ι) (hz : ∀ j, j ≠ i → count q B S (U j) = 0) :
    count q B S W = count q B S (U i) := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  refine count_compare .rfl fun hi _ => ?_
  rw [count_eq_raw hi, count_eq_raw hi]
  obtain ⟨hf, hp⟩ := (integrality_iff_raw hq hS).mp hi
  refine hf.absoluteDegree_one_piece hp (restricted_isolatedLocus hq hS hI)
    (fun i => sobolevLocus q B S (U i)) (fun i => restricted_isolatedLocus hq hS (hu i))
    ?_ ?_ i (fun j hj => by rw [← count_eq_raw hi]; exact hz j hj)
  · intro i j hij
    exact sobolevLocus_disjoint hS (hu i).stable
      (fun z sol h h' => hij (hd z sol _ _ h h'))
  · exact sobolevLocus_iUnion U he

omit [MeasurableSpace X] [BorelSpace X] in
/-- Two regular orbits related by an orientation-preserving gauge outside the cut. -/
public theorem count_two (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hS : IsOpenGaugeCondition B S)
    (hi : HasIntegralCount q B S) (hI : IsolatedLocus q B S W)
    (z z' : Configuration X) (hz : SolutionSet q B z) (hw : W z) (hw' : W z')
    (hr : ∀ dz : Configuration X, B.configDifferences.SmoothSection ⊤ dz → q.linearization B z dz = 0 →
      ∃ ξ, B.gaugeAlgebraBundle.SmoothSection ⊤ ξ ∧ B.actionDerivative ξ z = dz)
    (hd : ∀ g, B.Gauge B ⊤ g → g ∈ S → B.act B g z ≠ z')
    (he : ∀ y, SolutionSet q B y → W y →
      ∃ g, B.Gauge B ⊤ g ∧ g ∈ S ∧ (B.act B g z = y ∨ B.act B g z' = y))
    (hm : ∃ h, B.Gauge B ⊤ h ∧ PreservesOrientation q B h ∧ B.act B h z = z') :
    count q B S W = 2 := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  obtain ⟨h, hg, hpos, hact⟩ := hm
  have hz' : SolutionSet q B z' := hact ▸ hz.act hq rfl hg

  let g : SobolevGaugeGroup B (gaugeOrder+2) := SobolevGaugeGroup.mk h (SobolevGaugeGroup.sobolevGauge_of_smooth B _ hg.rotationBundle (hg.of_le le_top).smoothBundleMap)
  let a := configurationAction B (gaugeOrder+1)
  let b := outputRepresentation B gaugeOrder
  let x := toConfigurationSpace B (gaugeOrder+1) z
  let y := toConfigurationSpace B (gaugeOrder+1) z'
  have ex : configuration x = z := config_toConfigurationSpace (sobolevConfig_of_xSm hz.1)
  have ey : configuration y = z' := config_toConfigurationSpace (sobolevConfig_of_xSm hz'.1)
  have act : a.act g x = y := by
    apply config_injective
    rw [config_configurationAction_act, ex, ey]
    exact hact
  have hx : x ∈ sobolevLocus q B S W := mem_sobolevLocus_toConfigurationSpace hz hw
  have hy : y ∈ sobolevLocus q B S W := mem_sobolevLocus_toConfigurationSpace hz' hw'

  rw [count_eq_raw hi]
  obtain ⟨hf, hp⟩ := (integrality_iff_raw hq hS).mp hi
  refine degree_two_orbits (u := a.lin g) (v := b.lin g) (w := Lie.Ad (SobolevGaugeGroup B (gaugeOrder+2)) g)
    hf hp (hI.sobolev_isolatedLocus hq hS) hx hy ?_ ?_ ?_ ?_ ?_
  · -- the cut orbits are distinct by regularity of transporting gauges
    intro e
    obtain ⟨k, hk, hkS, e⟩ :=
      (cutConfigurationAction_orbit_iff hS hz.1 hz'.1).mp ((cutConfigurationAction B S).q_eq_q.mp e)
    exact hd k hk hkS e
  · -- exhaust the isolated solution set by orbits
    rintro u ⟨z'', hz'', hw'', k', rfl⟩
    rw [(cutConfigurationAction B S).q_act]
    obtain ⟨k, hk, hkS, e | e⟩ := he z'' hz'' hw''
    · exact Or.inl ((cutConfigurationAction B S).q_eq_q.mpr
        ((cutConfigurationAction_orbit_iff hS hz.1 hz''.1).mpr ⟨k, hk, hkS, e⟩))
    · exact Or.inr ((cutConfigurationAction B S).q_eq_q.mpr
        ((cutConfigurationAction_orbit_iff hS hz'.1 hz''.1).mpr ⟨k, hk, hkS, e⟩))
  · -- smooth exactness suffices
    exact ker_le_of_smoothExact hq (ex.symm ▸ hz.1)
      (Q_eq_zero_of_mem_sobolevLocus hq hx) (ex.symm ▸ hr)
  · -- pair isomorphism may use the full group
    rw [← act]
    exact (monopoleMap_index hq).equiv.iso g x
  · -- its action respects a continuous orientation
    rw [← act]
    intro o ho
    exact (preservesOrientation_iff_monopoleMap g).mp hpos o ho x

end Calculation

section Transport

omit [MeasurableSpace X] [BorelSpace X] in
public theorem index_iso
    (hB : B.Regular ⊤) (hB' : B'.Regular ⊤) (hrot : B.rotationBundle = B'.rotationBundle)
    (hq : q.RegularBackground B.rotationBundle)
    (u : X → SpinGaugeGroup) (hu : B.Gauge B' ⊤ u) :
    monopoleIndex q B = monopoleIndex q B' := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  have : Fact (B'.Regular ⊤) := ⟨hB'⟩
  obtain ⟨e, _⟩ := exists_iso hrot hq u hu
  have hf := monopoleMap_index hq
  have hf' := monopoleMap_index (B := B') (q := q) (hrot ▸ hq)
  have hf'' := (e.global_iff hf.aGood hf'.aGood hf.bGood hf'.bGood).mp hf
  exact (hf''.index 0).symm.trans (hf'.index 0)

omit [MeasurableSpace X] [BorelSpace X] in
public theorem preservesOrientation_iso
    (hB : B.Regular ⊤) (hB' : B'.Regular ⊤) (hrot : B.rotationBundle = B'.rotationBundle)
    (hq : q.RegularBackground B.rotationBundle)
    (u : X → SpinGaugeGroup) (hu : B.Gauge B' ⊤ u)
    (g : X → SpinGaugeGroup) :
    PreservesOrientation q B g ↔ PreservesOrientation q B' (u * g * u⁻¹) := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  have : Fact (B'.Regular ⊤) := ⟨hB'⟩
  obtain ⟨e, he, _⟩ := exists_iso hrot hq u hu
  have hf := monopoleMap_index hq
  have hf' := monopoleMap_index (B := B') (q := q) (hrot ▸ hq)
  rw [← index_iso hB hB' hrot hq u hu] at hf'
  rw [preservesOrientation_iff, preservesOrientation_iff, e.right_inv.surjective.forall]
  refine forall_congr' fun g => ?_
  rw [he, mul_left_inj, mul_right_inj, e.positive_iff hf hf' g]

omit [MeasurableSpace X] [BorelSpace X] in
public theorem integrality_iso
    (hB : B.Regular ⊤) (hB' : B'.Regular ⊤) (hrot : B.rotationBundle = B'.rotationBundle)
    (hq : q.RegularBackground B.rotationBundle)
    (u : X → SpinGaugeGroup) (hu : B.Gauge B' ⊤ u)
    (he : ∀ g, B.Gauge B ⊤ g → (g ∈ S ↔ u * g * u⁻¹ ∈ S')) :
    HasIntegralCount q B S ↔ HasIntegralCount q B' S' := by
  rw [integrality_iff, integrality_iff, index_iso hB hB' hrot hq u hu]
  have hs : Function.Surjective (fun g => u * g * u⁻¹) :=
    fun g => ⟨u⁻¹ * g * u, by simp [mul_assoc]⟩
  refine and_congr_right fun _ => ?_
  conv_rhs => rw [hs.forall]
  refine forall_congr' fun g => ?_
  have hg : B.Gauge B ⊤ g ↔ B'.Gauge B' ⊤ (u * g * u⁻¹) := by
    constructor
    · exact fun h => (hu.mul h).mul hu.inv
    · intro h
      have h' : B.Gauge B ⊤ (u⁻¹ * (u * g * u⁻¹) * u) := (hu.inv.mul h).mul hu
      simpa [mul_assoc] using h'
  rw [← hg]
  refine imp_congr_right fun h => ?_
  rw [← he _ h, preservesOrientation_iso hB hB' hrot hq u hu]

private def cutIso [Fact (B.Regular ⊤)] [Fact (B'.Regular ⊤)] (e : FullIso q B B')
    (he : ∀ g, g ∈ cutSubgroup B S ↔ e.groupHom g ∈ cutSubgroup B' S') :
    Degree.EquationIso (cutConfigurationAction B S) (cutOutputRepresentation B S) (monopoleMap B q gaugeOrder)
      (cutConfigurationAction B' S') (cutOutputRepresentation B' S') (monopoleMap B' q gaugeOrder) where
  groupHom := (e.groupHom.comp (cutSubgroup B S).inclG).codRestrictOpen _
    (fun g => (he _).mp g.property)
  inverseHom := (e.inverseHom.comp (cutSubgroup B' S').inclG).codRestrictOpen _
    (fun g => (he (e.inverseHom g)).mpr (by rw [e.right_inv]; exact g.property))
  left_inv g := Subtype.ext (e.left_inv g.val)
  right_inv g := Subtype.ext (e.right_inv g.val)
  domainEquiv := e.domainEquiv
  targetEquiv := e.targetEquiv
  map_action g := e.map_action g.val
  map_representation g := e.map_representation g.val
  map_f := e.map_f

omit [MeasurableSpace X] [BorelSpace X] in
public theorem count_iso
    (hB : B.Regular ⊤) (hB' : B'.Regular ⊤) (hrot : B.rotationBundle = B'.rotationBundle)
    (hq : q.RegularBackground B.rotationBundle)
    (u : X → SpinGaugeGroup) (hu : B.Gauge B' ⊤ u)
    (hS : IsOpenGaugeCondition B S) (hS' : IsOpenGaugeCondition B' S')
    (he : ∀ g, B.Gauge B ⊤ g → (g ∈ S ↔ u * g * u⁻¹ ∈ S'))
    (hI : IsolatedLocus q B S W)
    (hw : ∀ z, SolutionSet q B z → (W z ↔ W' (B.act B' u z))) :
    count q B S W = count q B' S' W' := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  have : Fact (B'.Regular ⊤) := ⟨hB'⟩
  refine count_compare (integrality_iso hB hB' hrot hq u hu he) fun i i' => ?_
  obtain ⟨e, hgh, hxe⟩ := exists_iso hrot hq u hu

  -- Compatibility of the gauge condition in the larger, Sobolev group follows by density.
  have hs : ∀ g, g ∈ cutSubgroup B S ↔ e.groupHom g ∈ cutSubgroup B' S' := by
    let k : SobolevGaugeGroup B (gaugeOrder+2) ≃ₜ SobolevGaugeGroup B' (gaugeOrder+2) :=
      { toFun := e.groupHom
        invFun := e.inverseHom
        left_inv := e.left_inv
        right_inv := e.right_inv
        continuous_toFun := e.groupHom.continuous
        continuous_invFun := e.inverseHom.continuous }
    refine (SobolevGaugeGroup.dense_smooth B _).induction ?_ (k.isClosed_setOfPred_iff
      (cutSubgroup B S).isClopen (cutSubgroup B' S').isClopen)
    intro g hg
    rw [mem_cutSubgroup hS, mem_cutSubgroup hS', hgh]
    exact he _ ⟨hg, g.rot⟩
  let d := cutIso e hs
  have hq' : q.RegularBackground B'.rotationBundle := hrot ▸ hq
  obtain ⟨hf, ho⟩ := (integrality_iff_raw hq hS).mp i
  obtain ⟨hf', _⟩ := (integrality_iff_raw hq' hS').mp i'
  rw [count_eq_raw i, count_eq_raw i']
  refine d.absoluteDegree_eq hf hf' ho (hI.sobolev_isolatedLocus hq hS) ?_

  -- The Sobolev isolated solution sets correspond by transporting the saturating data.
  change ∀ z, SolutionSet q B z →
      d.domainEquiv (toConfigurationSpace B (gaugeOrder + 1) z) = toConfigurationSpace B' (gaugeOrder + 1) (B.act B' u z) at hxe
  intro x
  constructor
  · rintro ⟨z, hz, hzW, g, rfl⟩
    refine ⟨_, hz.act hq hrot hu, (hw _ hz).mp hzW, d.groupHom g, ?_⟩
    rw [d.map_action, hxe z hz]
  · rintro ⟨z', hz', hzW', g', hx⟩
    let z := B'.act B u⁻¹ z'
    have hz : SolutionSet q B z := hz'.act hq' hrot.symm hu.inv
    have ez : B.act B' u z = z' := by
      have hui : B'.Gauge B ⊤ u⁻¹ := hu.inv
      simpa only [inv_inv] using Bundle.act_inv_act (hB'.of_le le_top) (hB.of_le le_top)
        (hui.of_le le_top).smoothBundleMap z'
    obtain ⟨g, rfl⟩ := d.right_inv.surjective g'
    refine ⟨z, hz, (hw _ hz).mpr (ez.symm ▸ hzW'), g, d.domainEquiv.injective ?_⟩
    rw [d.map_action, hxe z hz, ez, hx]

end Transport

end Yamabe.Fredholm

end

end OAI
