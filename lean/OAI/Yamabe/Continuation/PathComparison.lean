module

public import OAI.Yamabe.Continuation.MaximumBound
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.RoundObstruction.CountedEndpoint
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Continuation.Strata
import OAI.Yamabe.Fredholm.MonopoleCount
import OAI.Yamabe.Fredholm.ClosedEquations
import OAI.Yamabe.Degree.EquationIsomorphism
import OAI.Yamabe.Fredholm.GaugeIsomorphism
import OAI.Yamabe.RoundObstruction.SobolevEndpoint
import OAI.Yamabe.Index.TopologicalSphereIndex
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

/-!
The comparison on compactified layers gives equality of the endpoint counts for a path of monopole
equations on an oriented topological four-sphere.
-/

namespace OAI

noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Continuation.DegreeComparison
open Manifolds Monopole RoundSphere Clutching Fredholm Set Gauge ResolventProbe PerturbedEquations RoundObstruction
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [Boundaryless X] [CompactSpace X] [ConnectedSpace X]
variable {P : Bundle X SO4} {o : Orientation X}

local notation "m" => gaugeOrder

structure ComparisonData (r : ChargeRepresentatives P) (q : ℝ → Equation X) : Prop where
  path : Equation.RegularFamily P q
  ori : ∀ t, (q t).solderForm.orient = r.θ.orient
  normalized : Index.SplitIndexNormalized P r.θ.orient

namespace ComparisonData
variable {r : ChargeRepresentatives P} {q : ℝ → Equation X}
variable (H : ComparisonData r q)
include H

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] [ConnectedSpace X] in
theorem goodP (t : ℝ) : (q t).RegularBackground P :=
  H.path.apply t r.regularBundle

variable (k : NegativeCharge)
local notation "B" => r.representative k.val

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [Boundaryless X] [CompactSpace X] [ConnectedSpace X] in
theorem goodEq (t : ℝ) : (q t).RegularBackground (B).rotationBundle := by
  rw [r.rotationBundle_representative]
  exact H.goodP t

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] [ConnectedSpace X] in
theorem negative (t : ℝ) (i : Fin 3) : charge (q t).solderForm.orient (B).adjointGaugeBundle
    (some i) < 0 := by
  apply negative_of_le_target
  rw [r.charge_representative (H.ori t).symm, ofTriple_le_target]
  exact k.le

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] [ConnectedSpace X] in
theorem normalized_at_time (t : ℝ) : Index.SplitIndexNormalized (B).rotationBundle
    (q t).solderForm.orient := by
  rw [r.rotationBundle_representative, H.ori]
  exact H.normalized

omit [ConnectedSpace X] in
theorem fredholmEquation (t : ℝ) :
    Degree.FredholmEquation (configurationAction B (m + 1)) (outputRepresentation B m) (monopoleMap B (q t) m) k.expectedDimension := by
  have hi : monopoleIndex (q t) B = k.expectedDimension := by
    apply Int.cast_injective (α := ℝ)
    rw [Index.index_on_topologicalSphere r.topologicalSphere (H.normalized_at_time k t) (r.regular_representative _) (H.goodEq k t)]
    simp [r.charge_representative (H.ori t).symm, NegativeCharge.expectedDimension]
  rw [← hi]
  exact monopoleMap_index (H.goodEq k t)

/-- The layer at an admissible charge is good: Fredholm, orientable when needed,
with perturbations (compact derivative) that span by scalar fields. -/
theorem regular_equation : (L r q k).RegularEquation where
  fredholmEquation := H.fredholmEquation k
  orient _ := Index.orientable_on_topologicalSphere r.topologicalSphere (H.goodEq k 0)
  smooth := by
    have hp : Equation.RegularFamily (B).rotationBundle q := by rw [r.rotationBundle_representative]; exact H.path
    exact (smooth_Q B m hp).contDiff
  probe_smooth σ :=
    σ.configurationOperator_contDiff (r.regular_representative _) (r.rotationBundle_representative _) H.path
  probe_equivariant σ t :=
    σ.configurationOperator_equivariant (r.rotationBundle_representative _) (H.goodP t)
  probe_compact σ t :=
    σ.configurationOperator_compact (r.regular_representative _) (r.rotationBundle_representative _) (H.goodP t)
  openU := isOpen_freeLocus B (m + 1)
  stable := stable_freeLocus B (m + 1)
  free _ hx :=
    freeLocus_free r.topologicalSphere (r.rotationBundle_representative _) (H.goodP 0) (H.negative k 0) hx
  span :=
    StratumInduction.Lifting.free_span r.topologicalSphere (r.rotationBundle_representative _) H.goodP (H.negative k)

/-- Configuration space in this layer has no rational cohomology
in the virtual dimension with time: it is odd! -/
theorem acyclic :
    (Cohomology.AlexanderSpanier.cochainComplex (L r q k).Configuration).Vanishes (L r q k).index := by
  have h := H.regular_equation k
  exact RationalCohomology.even_config r.topologicalSphere B (m + 1) (configurationAction B (m + 1))
    (h.fredholmEquation 0).aGood h.openU h.stable h.free (k.expectedDimension + 1) k.dim_even.add_one

omit [ConnectedSpace X] in
/-- The fixed locus for the gauge circle has low virtual dimension. -/
theorem fixed_index_bound :
    (fixedPair (cfgSign B (m + 1)) (eqSign B m)
      (Degree.linearization (configurationAction B (m + 1)) (monopoleMap B (q 0) m) 0)).index ≤ -3 := by
  apply (Int.cast_le (R := ℝ)).mp
  refine (Index.fixed_index_le_on_topologicalSphere r.topologicalSphere (H.normalized_at_time k 0) (H.goodEq k 0) m).trans ?_
  have a := H.negative k 0 0
  have b := H.negative k 0 1
  have c := H.negative k 0 2
  push_cast
  linarith

omit H in
omit [BorelSpace X] [Boundaryless X] [ConnectedSpace X] in
theorem circle_act (x : Fixed (cfgSign B (m + 1))) (z : Circle) :
    (configurationAction B (m + 1)).act (gaugeCircle B (m + 2) z) x = x := by
  rw [AffineAction.act, gaugeCircle_noshift, add_zero]
  exact cfgSign_fixed_circle B (m + 1) x z

omit [BorelSpace X] [ConnectedSpace X] in
theorem proj_probe (σ : Source P) (t : ℝ)
    (x : Fixed (cfgSign B (m + 1))) :
    (proj (eqSign B m) (σ.configurationOperator (q t) B m x)).val = σ.configurationOperator (q t) B m x := by
  apply coe_proj_of_fix (eqSign_involutive B m)
  have h := σ.configurationOperator_equivariant (r.rotationBundle_representative k.val) (H.goodP t)
    (gaugeCircle B (m + 2) (-1)) x
  rw [circle_act] at h
  exact h.symm

/-- Input for partner construction. On the complementary stratum
(trilinear present, charged part absent), reduce to invariants for
the gauge circle, which are already the invariants for the central
sign in that circle. Among other things we need spanning by probes
in the fixed directions, and low index there. -/
theorem circle :
    CircleStabilizer (L r q k) (T r q k) (gaugeCircle B (m + 2)) (-1) where
  rank := Module.finrank_self ℝ
  sq := by simp
  injective := gaugeCircle_injective B (m + 2)
  central := gaugeCircle_central B (m + 2)
  shift_eq_zero := gaugeCircle_noshift B (m + 1)
  config_fixed := cfgSign_fixed_circle B (m + 1)
  eq_fixed := eqSign_fixed_circle B m
  tri_open := isOpen_trilinearLocus B (m + 1)
  tri_stable := stable_trilinearLocus B (m + 1)
  split := freeLocus_split B (m + 1)
  stab _ hx _ hg :=
    trilinearLocus_stab r.topologicalSphere (r.rotationBundle_representative _) (H.goodP 0) (H.negative k 0) hx hg
  fixed_index_bound := H.fixed_index_bound k
  span :=
    StratumInduction.Lifting.fixed_span r.topologicalSphere (r.rotationBundle_representative _) H.goodP (H.negative k)
      (Subtype.val : Fixed (cfgSign B (m + 1)) → _)
      (fun _ h => h) (fun σ t x _ => H.proj_probe k σ t x)

omit H in
omit [BorelSpace X] [Boundaryless X] in
theorem mem_of_free {x : ConfigurationSpace B (m + 1)}
    (ht : x ∈ trilinearLocus B (m + 1))
    (hf : (configurationAction B (m + 1)).Free x) :
    x ∈ freeLocus B (m + 1) := by
  rw [freeLocus_split]
  refine ⟨ht, fun hx => ?_⟩
  have hz : (-1 : Circle) ≠ 1 := by
    intro h
    have := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at this
  apply hz
  apply gaugeCircle_injective B (m + 2)
  rw [map_one]
  exact hf (circle_act k ⟨x, hx⟩ (-1))

/-- Translate an endpoint hypothesis for the layer comparison.
At this time there are no roots in the lower charges; all roots at
target are in its principal stratum, and we get the prescribed count. -/
theorem endpoint (hro : r.θ.orient = o) (c : Compactification r q m)
    (t : ℝ) {n : ℕ} (hc : SobolevEndpoint o P (q t) n) :
    (∀ j x, (L r q j).f t x = 0 → j = NegativeCharge.top ∧ x ∈ (L r q j).U) ∧
    (L r q NegativeCharge.top).count t = n := by
  -- Transport the isolated solution set and count to the canonical target bundle.
  obtain ⟨B₀, hB, rot, hk, counted⟩ := hc.counted
  obtain ⟨u, hu⟩ := r.gauge_equiv_representative hro hB.out rot (n := NegativeCharge.top.val) hk
  have hqb : (q t).RegularBackground B₀.rotationBundle := by rw [rot]; exact H.goodP t
  obtain ⟨e⟩ := monopoleMap_iso (rot.trans (r.rotationBundle_representative _).symm) hqb u hu
  have target := counted.map (H.goodEq NegativeCharge.top t) e
  let l := L r q NegativeCharge.top
  let K : Set l.X := {x | l.f t x = 0}
  have hU (x : l.X) (hx : l.f t x = 0) : x ∈ l.U :=
    mem_of_free NegativeCharge.top (roots_tri c t NegativeCharge.top x hx) (target.isolatedLocus.free x hx)
  constructor
  · intro j x hx
    by_cases ht : j = NegativeCharge.top
    · subst j
      exact ⟨rfl, hU x hx⟩
    exfalso
    refine hc.noLowerSolutions _ (r.rotationBundle_representative _) ?_ x hx
    rw [r.charge_representative hro, ofTriple_lt_target]
    exact lt_of_le_of_ne j.le (fun e => ht (Subtype.ext e))
  · have hKe : K = l.roots t :=
      Set.ext fun x => ⟨fun hx => ⟨hU x hx, hx⟩, fun hx => hx.2⟩
    have : Degree.absoluteDegree l.a l.b (l.f t) K = n := target.degree
    rw [hKe] at this
    exact this

end ComparisonData

omit [ConnectedSpace X] in
/-- A counted endpoint supplies a base case for the index calculation. -/
theorem normalized_of_endpoint {q : Equation X} {n : ℕ} (ht : TopologicalSphere X)
    (hq : q.RegularBackground P)
    (ho : q.solderForm.orient = o) (hc : SobolevEndpoint o P q n) :
    Index.SplitIndexNormalized P o := by
  subst o
  obtain ⟨B, hB, rot, hk, counted⟩ := hc.counted
  subst P
  apply Index.splitIndexNormalized_of_target ht hB.out hq hk
  exact ((monopoleMap_index hq).index 0).symm.trans (counted.fredholm.index 0)

/-- Endpoint comparison theorem. See also `OAI.Yamabe.Continuation.PathComparison`. -/
public theorem _root_.OAI.Yamabe.Continuation.count_equal
    (ht : TopologicalSphere X) (hP : P.Regular ⊤)
    (q : ℝ → Equation X) (hq : Equation.RegularFamily P q)
    (ho : ∀ t, (q t).solderForm.orient = o)
    (hmax : UniformMaximumBound P q)
    {n n' : ℕ}
    (h0 : SobolevEndpoint o P (q 0) n)
    (h1 : SobolevEndpoint o P (q 1) n') :
    n = n' := by
  have hg := hq.apply 0 hP
  obtain ⟨r, hr⟩ := exists_chargeRepresentatives ht hP (θ := (q 0).solderForm) (fun x => hg.solder x (mem_univ x))
  have hro : r.θ.orient = o := by rw [hr, ho]
  have H : ComparisonData r q :=
    ⟨hq, fun t => (ho t).trans hro.symm, by
      rw [hro]; exact normalized_of_endpoint ht hg (ho _) h0⟩
  obtain ⟨c⟩ := exists_compactification r q hq H.ori hmax m
  obtain ⟨start, hstart⟩ := H.endpoint hro c 0 h0
  obtain ⟨finish, hfinish⟩ := H.endpoint hro c 1 h1
  rw [← hstart, ← hfinish]
  exact split_compare (L r q) (T r q) (observation c) H.regular_equation
    (fun j s => tri c s j) (sound c) H.acyclic
    (fun j => (H.circle j).partner (H.regular_equation j))
    NegativeCharge.dim_top start finish

end Yamabe.Continuation.DegreeComparison

end

end OAI
