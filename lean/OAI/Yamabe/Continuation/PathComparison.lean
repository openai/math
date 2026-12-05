module

public import OAI.Yamabe.Continuation.MaximumBound
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.RoundSphere.RoundGeometry
public import OAI.Yamabe.Clutching.ChernWeil
public import OAI.Yamabe.Manifolds.Solder.InducedOrientation
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Fredholm.ClosedEquations
import OAI.Yamabe.Continuation.Strata
import OAI.Yamabe.Fredholm.MonopoleCount
import OAI.Yamabe.Degree.EquationIsomorphism
import OAI.Yamabe.Fredholm.GaugeIsomorphism
import OAI.Yamabe.Fredholm.RestrictedGaugeGroup
import OAI.Yamabe.Gauge.MonopoleMap
import OAI.Yamabe.Degree.GaugeDegree
import OAI.Yamabe.Fredholm.SobolevIsolation
import OAI.Yamabe.Degree.IsomorphismInvariance
import OAI.Yamabe.Clutching.Classification
import OAI.Yamabe.Index.TargetIntegrality
import OAI.Yamabe.Index.FixedIndex
import OAI.Yamabe.Gauge.SobolevEquation
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Gauge.OpenConditions
import OAI.Yamabe.Continuation.ConfigurationSources
import OAI.Yamabe.Continuation.ConfigurationVanishing
import OAI.Yamabe.Continuation.GaugeSpan
import OAI.Yamabe.Continuation.Compactification
import OAI.Yamabe.Continuation.FixedStratum
import OAI.Yamabe.Continuation.FixedEquations
import OAI.Yamabe.Continuation.Stabilizers

namespace OAI

/-!
# Application of the layer comparison argument
-/

noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Continuation.DegreeComparison
open Manifolds Monopole RoundSphere Clutching Fredholm Set Gauge ResolventProbe PerturbedEquations
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
variable {P : Bundle X SO4} {o : Orientation X}

local notation "m" => gaugeOrder

structure ComparisonData (r : RoundGeometry P) (q : ℝ → Equation X) : Prop where
  path : Equation.RegularFamily P q
  ori : ∀ t, (q t).solderForm.orient = r.solderForm.orient

namespace ComparisonData
variable {r : RoundGeometry P} {q : ℝ → Equation X}
variable (H : ComparisonData r q)
include H

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] [ConnectedSpace X] in
theorem goodP (t : ℝ) : (q t).RegularBackground P :=
  H.path.apply t r.smoothBundle

variable (k : NegativeCharge)
local notation "B" => r.canonical k.val

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] [ConnectedSpace X] in
theorem goodEq (t : ℝ) : (q t).RegularBackground (B).rotationBundle := by
  rw [r.canonical_rot]
  exact H.goodP t

omit [ConnectedSpace X] in
theorem negative (t : ℝ) (i : Fin 3) : charge (q t).solderForm.orient (B).adjointGaugeBundle
    (some i) < 0 := by
  apply negative_of_le_target
  rw [r.charge_canonical (H.ori t).symm, ofTriple_le_target]
  exact k.le

omit [ConnectedSpace X] in
theorem fredholmEquation (t : ℝ) :
    Degree.FredholmEquation (configurationAction B (m+1)) (outputRepresentation B m) (monopoleMap B (q t) m) k.expectedDimension := by
  have hi : monopoleIndex (q t) B = k.expectedDimension := by
    apply Int.cast_injective (α := ℝ)
    rw [Index.sphere_index r.spherical (r.canonical_good _) (H.goodEq k t)]
    simp [r.charge_canonical (H.ori t).symm, NegativeCharge.expectedDimension]
  rw [← hi]
  exact monopoleMap_index (H.goodEq k t)

/-- The layer at an admissible charge is good: Fredholm, orientable,
with compact perturbations that span by scalar fields. -/
theorem regular_equation : (L r q k).RegularEquation where
  fredholmEquation := H.fredholmEquation k
  orient _ := Index.sphere_orientable r.spherical (H.goodEq k 0)
  smooth := by
    have hp : Equation.RegularFamily (B).rotationBundle q := by rw [r.canonical_rot]; exact H.path
    exact (smooth_Q B m hp).contDiff
  probe_smooth σ :=
    σ.configurationOperator_contDiff (r.canonical_good _) (r.canonical_rot _) H.path
  probe_equivariant σ t :=
    σ.configurationOperator_equivariant (r.canonical_rot _) (H.goodP t)
  probe_compact σ t :=
    σ.configurationOperator_compact (r.canonical_good _) (r.canonical_rot _) (H.goodP t)
  openU := isOpen_freeLocus B (m+1)
  stable := stable_freeLocus B (m+1)
  free _ hx :=
    freeLocus_free r.spherical (r.canonical_rot _) (H.goodP 0) (H.negative k 0) hx
  span :=
    StratumInduction.Lifting.free_span r.spherical (r.canonical_rot _) H.goodP (H.negative k)

/-- Configuration space in this layer has no rational cohomology
in the parametrized virtual dimension: it is odd! -/
theorem acyclic :
    (Cohomology.AlexanderSpanier.cochainComplex (L r q k).Configuration).Vanishes (L r q k).index := by
  have h := H.regular_equation k
  exact RationalCohomology.even_config r.spherical B (m+1) (configurationAction B (m+1))
    (h.fredholmEquation 0).aGood h.openU h.stable h.free (k.expectedDimension + 1) k.dim_even.add_one

omit [ConnectedSpace X] in
/-- The fixed locus for the gauge circle has low virtual dimension. -/
theorem fixed_index_bound :
    (fixedPair (cfgSign B (m+1)) (eqSign B m)
      (Degree.linearization (configurationAction B (m+1)) (monopoleMap B (q 0) m) 0)).index ≤ -3 := by
  apply (Int.cast_le (R := ℝ)).mp
  rw [Index.sphere_fixed_index r.spherical (H.goodEq k 0)]
  have a := H.negative k 0 0
  have b := H.negative k 0 1
  have c := H.negative k 0 2
  push_cast
  linarith

omit H [MeasurableSpace X] [BorelSpace X] [Boundaryless X] [ConnectedSpace X] in
theorem circle_act (x : Fixed (cfgSign B (m+1))) (z : Circle) :
    (configurationAction B (m+1)).act (gaugeCircle B (m+2) z) x = x := by
  rw [AffineAction.act, gaugeCircle_noshift, add_zero]
  exact cfgSign_fixed_circle B (m+1) x z

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem proj_probe (σ : Source P) (t : ℝ)
    (x : Fixed (cfgSign B (m+1))) :
    (proj (eqSign B m) (σ.configurationOperator (q t) B m x)).val = σ.configurationOperator (q t) B m x := by
  apply coe_proj_of_fix (eqSign_involutive B m)
  have h := σ.configurationOperator_equivariant (r.canonical_rot k.val) (H.goodP t)
    (gaugeCircle B (m+2) (-1)) x
  rw [circle_act] at h
  exact h.symm

theorem circle :
    CircleStabilizer (L r q k) (T r q k) (gaugeCircle B (m+2)) (-1) where
  rank := Module.finrank_self ℝ
  sq := by simp
  injective := gaugeCircle_injective B (m+2)
  central := gaugeCircle_central B (m+2)
  shift_eq_zero := gaugeCircle_noshift B (m+1)
  config_fixed := cfgSign_fixed_circle B (m+1)
  eq_fixed := eqSign_fixed_circle B m
  tri_open := isOpen_trilinearLocus B (m+1)
  tri_stable := stable_trilinearLocus B (m+1)
  split := freeLocus_split B (m+1)
  stab _ hx _ hg :=
    trilinearLocus_stab r.spherical (r.canonical_rot _) (H.goodP 0) (H.negative k 0) hx hg
  fixed_index_bound := H.fixed_index_bound k
  span :=
    StratumInduction.Lifting.fixed_span r.spherical (r.canonical_rot _) H.goodP (H.negative k)
      (Subtype.val : Fixed (cfgSign B (m+1)) → _)
      (fun _ h => h) (fun σ t x _ => H.proj_probe k σ t x)

omit H [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem mem_of_free {x : ConfigurationSpace B (m+1)}
    (ht : x ∈ trilinearLocus B (m+1))
    (hf : (configurationAction B (m+1)).Free x) :
    x ∈ freeLocus B (m+1) := by
  rw [freeLocus_split]
  refine ⟨ht, fun hx => ?_⟩
  have hz : (-1 : Circle) ≠ 1 := by
    intro h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  apply hz
  apply gaugeCircle_injective B (m+2)
  rw [map_one]
  exact hf (circle_act k ⟨x,hx⟩ (-1))

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] in
/-- Smooth emptiness gives emptiness in Sobolev too. -/
theorem empty (t : ℝ)
    (h : ∀ z, (B).SmoothConfig ⊤ z → (q t).operator B z ≠ 0)
    (x : (L r q k).X) :
    (L r q k).f t x ≠ 0 := by
  intro hx
  have hm : x ∈ sobolevLocus (q t) B univ (fun _ => True) := by
    rw [sobolevLocus_true (H.goodEq k t)]
    exact hx
  rw [sobolevLocus_empty (fun z hz _ => h z hz.1 hz.2)] at hm
  exact hm

end ComparisonData

omit [ConnectedSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Transporting to a raw problem on an isomorphic bundle. -/
theorem to_raw {B B' : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] [Fact (B'.Regular ⊤)]
    {q : Equation X} (rot : B.rotationBundle = B'.rotationBundle)
    (hq : q.RegularBackground B.rotationBundle) (u) (hu : B.Gauge B' ⊤ u)
    (hi : IsolatedLocus q B univ (fun _ => True)) (hint : HasIntegralCount q B univ)
    (hr : Degree.FredholmEquation (configurationAction B' (m+1)) (outputRepresentation B' m) (monopoleMap B' q m) 0) :
    Degree.IsolatedLocus (configurationAction B' (m+1)) (monopoleMap B' q m) {x | monopoleMap B' q m x = 0} ∧
    count q B univ (fun _ => True) =
      Degree.absoluteDegree (configurationAction B' (m+1)) (outputRepresentation B' m) (monopoleMap B' q m) {x | monopoleMap B' q m x = 0} := by
  obtain ⟨e⟩ := monopoleMap_iso rot hq u hu
  obtain ⟨hg,ho⟩ := (integrality_iff_monopoleMap hq).mp hint
  have hs := monopole_isolatedLocus hq hi
  have he (x) : x ∈ sobolevLocus q B univ (fun _ => True) ↔ e.domainEquiv x ∈ {y | monopoleMap B' q m y = 0} := by
    rw [sobolevLocus_true hq, mem_ofPred, mem_ofPred, ← e.map_f]
    exact (map_eq_zero_iff _ e.targetEquiv.injective).symm
  rw [count_eq_monopoleMap hq hint hi]
  exact ⟨(e.isolatedLocus_iff he).mp hs, e.absoluteDegree_eq hg hr ho hs he⟩

public theorem count_zero
    (r : RoundGeometry P) (hro : r.solderForm.orient = o)
    (q : ℝ → Equation X) (hq : Equation.RegularFamily P q)
    (ho : ∀ t, (q t).solderForm.orient = o)
    (hmax : UniformMaximumBound P q)
    (lower : ∀ B : Bundle X SpinGaugeGroup, B.Regular ⊤ → B.rotationBundle = P →
      charge o B.adjointGaugeBundle < target → ∀ z, B.SmoothConfig ⊤ z → (q 0).operator B z ≠ 0)
    (finish : ∀ B : Bundle X SpinGaugeGroup, B.Regular ⊤ → B.rotationBundle = P →
      charge o B.adjointGaugeBundle ≤ target → ∀ z, B.SmoothConfig ⊤ z → (q 1).operator B z ≠ 0)
    (B : Bundle X SpinGaugeGroup) (hB : B.Regular ⊤) (rot : B.rotationBundle = P)
    (k : charge o B.adjointGaugeBundle = target)
    (isolatedSolutionLocus : IsolatedLocus (q 0) B univ (fun _ => True))
    (integ : HasIntegralCount (q 0) B univ) :
    count (q 0) B univ (fun _ => True) = 0 := by
  have H : ComparisonData r q := ⟨hq, fun t => (ho t).trans hro.symm⟩
  obtain ⟨c⟩ := exists_compactification r q hq H.ori hmax m

  -- Transport the isolated solution set and count to the canonical target bundle.
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  obtain ⟨u,hu⟩ := r.gauge_canonical hro hB rot (n := NegativeCharge.top.val) k
  have hqb : (q 0).RegularBackground B.rotationBundle := by rw [rot]; exact H.goodP 0
  let l := L r q NegativeCharge.top
  let K : Set l.X := {x | l.f 0 x = 0}
  obtain ⟨hK,he⟩ : Degree.IsolatedLocus l.a (l.f 0) K ∧
      count (q 0) B univ (fun _ => True) = Degree.absoluteDegree l.a l.b (l.f 0) K :=
    to_raw (rot.trans (r.canonical_rot _).symm) hqb u hu isolatedSolutionLocus integ
      (H.fredholmEquation NegativeCharge.top 0)

  -- At this charge all start solutions are in the principal stratum.
  have hU (x : l.X) (hx : l.f 0 x = 0) : x ∈ l.U :=
    ComparisonData.mem_of_free NegativeCharge.top (roots_tri c NegativeCharge.top x hx) (hK.free x hx)
  have hKe : K = l.roots 0 :=
    Set.ext fun x => ⟨fun hx => ⟨hU x hx,hx⟩,fun hx => hx.2⟩
  rw [he,hKe]

  -- Apply layer comparison.
  refine split_compare (L r q) (T r q) (observation c) H.regular_equation
    (fun j s => tri c s j) (sound c) H.acyclic
    (fun j => (H.circle j).partner (H.regular_equation j))
    NegativeCharge.dim_top ?_ ?_
  · intro j x hx
    by_cases ht : j = NegativeCharge.top
    · subst j
      exact ⟨rfl, hU x hx⟩
    exfalso
    refine H.empty j 0
      (lower _ (r.canonical_good _) (r.canonical_rot _) ?_) x hx
    rw [r.charge_canonical hro, ofTriple_lt_target]
    exact lt_of_le_of_ne j.le (fun e => ht (Subtype.ext e))
  · intro j
    refine H.empty j 1
      (finish _ (r.canonical_good _) (r.canonical_rot _) ?_)
    rw [r.charge_canonical hro, ofTriple_le_target]
    exact j.le

end Yamabe.Continuation.DegreeComparison

end
end OAI

namespace OAI

/-!
# Path comparison theorem

Specialized to the setting under contradiction where the filling has a sphere pack.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Continuation
open Manifolds Monopole RoundSphere Clutching Fredholm Set
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
variable {P : Bundle X SO4} {o : Orientation X}

/-- Path comparison, assuming no solutions at or below target charge at the finish,
    none below target at the start, and a free compact isolated solution set at target at the start
    comprising *all* solutions (compactness modulo gauge).

    Then the absolute count at the start is zero. -/
public theorem count_zero
    (r : RoundGeometry P) (hro : r.solderForm.orient = o)
    (q : ℝ → Equation X) (hq : Equation.RegularFamily P q)
    (ho : ∀ t, (q t).solderForm.orient = o)
    (hmax : UniformMaximumBound P q)
    (lower : ∀ B : Bundle X SpinGaugeGroup, B.Regular ⊤ → B.rotationBundle = P →
      charge o B.adjointGaugeBundle < target → ∀ z, B.SmoothConfig ⊤ z → (q 0).operator B z ≠ 0)
    (finish : ∀ B : Bundle X SpinGaugeGroup, B.Regular ⊤ → B.rotationBundle = P →
      charge o B.adjointGaugeBundle ≤ target → ∀ z, B.SmoothConfig ⊤ z → (q 1).operator B z ≠ 0)
    (B : Bundle X SpinGaugeGroup) (hB : B.Regular ⊤) (rot : B.rotationBundle = P)
    (k : charge o B.adjointGaugeBundle = target)
    (isolatedSolutionLocus : IsolatedLocus (q 0) B univ (fun _ => True))
    (integ : HasIntegralCount (q 0) B univ) :
    count (q 0) B univ (fun _ => True) = 0 :=
  DegreeComparison.count_zero r hro q hq ho hmax lower finish B hB rot k isolatedSolutionLocus integ

end Yamabe.Continuation

end OAI
