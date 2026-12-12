module

public import OAI.Yamabe.TorusCap.Marking.Neighborhood
public import OAI.Yamabe.Fredholm.ClosedEquations
import OAI.Yamabe.TorusCap.Marking.RestrictionRules
import OAI.Yamabe.TorusCap.DiskBundle.Space
import OAI.Yamabe.TorusCap.Marking.LocalDegree
import OAI.Yamabe.TorusCap.Marking.LabelBasic
import OAI.Yamabe.TorusCap.Deck.Cover
import OAI.Yamabe.TorusCap.Chambers.LabelFacts
import OAI.Yamabe.TorusCap.Chambers.LabelRoots
import OAI.Yamabe.Fredholm.MonopoleCount
import OAI.Yamabe.Index.OrientationSign
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Monopole.Families

/-!
# The old slope degree

At the canonical end of the opening, there is just one full gauge orbit.
Marking that orbit gives:
* an active label (and no other among the ones we use);
* a unique marked sector carrying the orbit, up to equivalence;
* **two** points in the marked count, not one. A gauge symmetry
  preserves this marking condition without itself respecting the
  cap frame up to null homotopy.
That gauge has positive orientation action, so the two points add.

These facts determine the absolute degree in every marked sector,
whenever integrality holds. They transport to the surgery equation
by island homotopy.
-/

namespace OAI

namespace Yamabe.TorusCap.Marking.OpeningConstruction

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Clutching.MarkedFillings Yamabe.Clutching Yamabe.Fredholm Yamabe.TorusCap.Chambers
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

theorem root {t : TorusAngles} (ht : t ∈ labels₂) :
    DiagonalTorus.gauge t.diag ^ Slope.old.multiplicity = GaugeGroup.z :=
  root_labels₂ ht

theorem only_active {t : TorusAngles} (ht : t ∈ labels₂)
    (h : IsConj (DiagonalTorus.gauge active₂.diag) (DiagonalTorus.gauge t.diag)) :
    t = active₂ := by
  rcases ht with e | hn
  · exact e
  · exact (inactive₂_not_conj hn h.symm).elim

venue X (Rn 4)
variable [Boundaryless X] [CompactSpace X]
variable {o : Orientation X} {P : Bundle X SO4} {j : DiskBundle → X} {r : DiskBundle → SO4} {q : Equation X}

section Orbit

variable {W : Bundle X SpinGaugeGroup → Configuration X → Prop} {B B' : Bundle X SpinGaugeGroup}
  {v v' : DiskBundle → SpinGaugeGroup} {z : Configuration X} {h : X → SpinGaugeGroup}
  (s : ReferenceData o P j r q W B v z h)
  (hj : Smooth ⊤ j)
include s hj

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [Boundaryless X] [CompactSpace X] in
theorem deck_marked (hw : W B (B.act B h z)) :
    marked .old active₂ j B v (W B) (B.act B h z) := by
  refine ⟨hw, ?_⟩
  have g₁ : B.Gauge B 1 h := s.gauge.of_le le_top
  rw [restriction_act hj s.good s.good s.isMark s.isMark g₁]
  exact (Label.mark_act_iff
    (xSm_restriction hj s.good s.isMark (s.sol.1.of_le le_top))
    (gauge_capGauge hj s.good s.good s.isMark s.isMark g₁)
    (t := active₂) (s.wind.symm ▸ Label.permits_active)).mpr s.marked.2

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [Boundaryless X] [CompactSpace X] in
/-- The second point is distinct even modulo the cut. -/
theorem distinct (full : IsolatedLocus q B Set.univ (W B))
    (g : X → SpinGaugeGroup) (hg : B.Gauge B ⊤ g) (cut : g ∈ gaugeSubgroup j v) :
    B.act B g z ≠ B.act B h z := by
  intro eq
  have b₁ : B.Regular 1 := s.good.of_le le_top
  have hg₁ := hg.smoothBundleMap.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
  have hh₁ := s.gauge.smoothBundleMap.of_le (show 1 ≤ (⊤ : ℕ∞) from le_top)
  have inv : B.SmoothBundleMap B 1 h⁻¹ := hh₁.inv
  have same : h⁻¹ * g = 1 := full.isFree s.sol s.marked.1
    (g := h⁻¹ * g) (s.gauge.inv.mul hg) trivial (by
      rw [Bundle.act_mul b₁ b₁ b₁ hg₁ inv, eq, Bundle.act_inv_act b₁ b₁ hh₁])
  have : g = h := by rw [← mul_inv_cancel_left h g, same, mul_one]
  subst g
  have wind := (Label.windingPair_eq_one_iff
    (gauge_capGauge hj s.good s.good s.isMark s.isMark (hg.of_le le_top))).mpr cut
  exact Label.centralInvolution_ne_one (congrArg Prod.fst (s.wind.symm.trans wind))

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [Boundaryless X] [CompactSpace X] in
/-- Any marked orbit, allowing also another marked bundle with any old label,
comes from one of the two canonical points by an isomorphism respecting the
marking up to homotopy. Its label must be active. -/
theorem classify {t : TorusAngles} (ht : t ∈ labels₂)
    (hB' : B'.Regular ⊤) (hr' : B'.rotationBundle = P) (hc' : charge o B'.adjointGaugeBundle = target)
    (hv' : IsMark j r B' v') (y : Configuration X) (hy : SolutionSet q B' y)
    (hm : marked .old t j B' v' (W B') y) :
    t = active₂ ∧ ∃ g, B.Gauge B' ⊤ g ∧ HomotopicToOne (capGauge j v v' g) ∧
      (B.act B' g z = y ∨ B.act B' g (B.act B h z) = y) := by
  obtain ⟨g, hg, rfl⟩ := s.unique _ hB' hr' hc' y hy hm.1
  have g₁ : B.Gauge B' 1 g := hg.of_le le_top
  have k := gauge_capGauge hj s.good hB' s.isMark hv' g₁
  have k₀ := k.of_le (show 0 ≤ (1 : ℕ∞) from bot_le)
  have c : Bundle.SmoothConfig 1 0 (restriction j B v z) :=
    xSm_restriction hj s.good s.isMark (s.sol.1.of_le le_top)
  have mark := hm.2
  rw [restriction_act hj s.good hB' s.isMark hv' g₁] at mark
  have ra := root active₂_mem
  have e : t = active₂ := only_active ht
    (Label.isConj_of_mark ra (root ht) c k s.marked.2 mark)
  subst t
  refine ⟨rfl, ?_⟩
  rcases Label.permits_cases (Label.permits_of_mark ra c k s.marked.2 mark) with w | w
  · exact ⟨g, hg, (Label.windingPair_eq_one_iff k₀).mp w, Or.inl rfl⟩
  have new : B.Gauge B' ⊤ (g * h⁻¹) := hg.mul s.gauge.inv
  refine ⟨g * h⁻¹, new, ?_, Or.inr ?_⟩
  · have hg₀ := gauge_capGauge hj s.good s.good s.isMark s.isMark
      (s.gauge.of_le (show 0 ≤ (⊤ : ℕ∞) from le_top))
    have inv : Bundle.Gauge 1 1 0 (capGauge j v v h)⁻¹ := hg₀.inv
    apply (Label.windingPair_eq_one_iff
      (gauge_capGauge hj s.good hB' s.isMark hv' (new.of_le le_top))).mp
    rw [capGauge_mul j v v v', capGauge_inv, Label.windingPair_mul k₀ inv,
      Label.windingPair_inv hg₀, w, s.wind, mul_inv_cancel]
  · have b₁ : B.Regular 1 := s.good.of_le le_top
    rw [← Bundle.act_mul b₁ b₁ (hB'.of_le le_top)
      (s.gauge.smoothBundleMap.of_le le_top) (new.smoothBundleMap.of_le le_top), inv_mul_cancel_right]

omit [BorelSpace X] in
theorem degree (hq : q.RegularBackground B.rotationBundle)
    (hw : W B (B.act B h z))
    (full : IsolatedLocus q B Set.univ (W B))
    (marked_island : IsolatedLocus q B (gaugeSubgroup j v) (marked .old active₂ j B v (W B)))
    (pos : PreservesOrientation q B h) :
    (count? q B (gaugeSubgroup j v) (marked .old active₂ j B v (W B))).getD 2 = 2 := by
  unfold count?
  split
  · rename_i hi
    exact count_two s.good hq (isOpenGaugeCondition_gaugeSubgroup hj s.good s.isMark) hi marked_island
      z (B.act B h z) s.sol s.marked (deck_marked s hj hw)
      s.regular (distinct s hj full)
      (fun y hy hm =>
        (classify s hj active₂_mem s.good s.rot s.charge s.isMark y hy hm).2)
      ⟨h, s.gauge, pos, rfl⟩
  · rfl

end Orbit

section Count

omit [MeasurableSpace X] [BorelSpace X] in
/-- Surgery-compatible transport of the optional count. -/
theorem transport {B : Bundle X SpinGaugeGroup} {S : GaugeCondition X}
    {f : ℝ → Equation X} {U : ℝ → Configuration X → Prop} {W : Configuration X → Prop}
    (hB : B.Regular ⊤) (hS : IsOpenGaugeCondition B S)
    (hf : Equation.RegularFamily B.rotationBundle f)
    (hi : IsolatedFamily f (Set.Icc 0 1) B S U)
    (he : f 1 = q)
    (hr : ∀ z, SolutionSet q B z → (W z ↔ U 1 z)) :
    count? q B S W = count? (f 0) B S (U 0) := by
  subst q
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have same := integrality_homotopy hB hf isPreconnected_Icc h1 h0 S
  unfold count?
  by_cases i : HasIntegralCount (f 1) B S
  · rw [ite_eq_left i, ite_eq_left (same.mp i), count_congr hr S,
      count_homotopy hB hf hS isPreconnected_Icc hi h1 h0]
  · rw [ite_eq_right i, ite_eq_right (mt same.mpr i)]

omit [MeasurableSpace X] [BorelSpace X] in
theorem occupied {B : Bundle X SpinGaugeGroup} {S : GaugeCondition X} {W : Configuration X → Prop}
    (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle) (hS : IsOpenGaugeCondition B S)
    (hn : (count? q B S W).getD 0 ≠ 0) :
    ∃ z, SolutionSet q B z ∧ W z := by
  by_contra hemp
  apply hn
  have hzero : count q B S W = 0 := count_empty hB hq hS
    (fun z hz hw => hemp ⟨z, hz, hw⟩)
  unfold count?
  split
  · exact hzero
  · rfl

end Count

section Path

variable (d : Opening o P j r q) (hP : P.Regular ⊤)
    (hj : Smooth ⊤ j)
    {t : TorusAngles} (ht : t ∈ labels₂)
    {B : Bundle X SpinGaugeGroup} (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hc : charge o B.adjointGaugeBundle = target)
    {v : DiskBundle → SpinGaugeGroup} (hv : IsMark j r B v)

include d hP hr

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [Boundaryless X] [CompactSpace X] in
theorem good (a : ℝ) : (d.path a).RegularBackground B.rotationBundle := by
  rw [hr]
  exact d.smooth.apply a hP

include hj ht hB hc hv

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X]
    [Boundaryless X] [CompactSpace X] in
theorem marked_path :
    IsolatedFamily d.path (Set.Icc 0 1) B (gaugeSubgroup j v)
      (fun a => marked .old t j B v (d.guard a B)) :=
  islandOn_marked hj hB hv (root ht) (fun a _ => good d hP hr a)
    ((d.isolatedLocusOn B hB hr hc).mono (Set.subset_univ _))
    (d.window B hB hr hc v hv)

omit [BorelSpace X] in
theorem slide :
    count? q B (gaugeSubgroup j v) (marked .old t j B v (fun _ => True)) =
      count? (d.path 0) B (gaugeSubgroup j v) (marked .old t j B v (d.guard 0 B)) :=
  transport hB (isOpenGaugeCondition_gaugeSubgroup hj hB hv) (by rw [hr]; exact d.smooth)
    (marked_path d hP hj ht hB hr hc hv) d.surgery fun z hz =>
      ⟨fun m => ⟨d.release B hB hr hc z hz.1 hz.2, m.2⟩, fun m => ⟨trivial, m.2⟩⟩

omit [BorelSpace X] in
theorem identify {B₀ : Bundle X SpinGaugeGroup} {v₀ : DiskBundle → SpinGaugeGroup}
    {z : Configuration X} {h : X → SpinGaugeGroup}
    (s : ReferenceData o P j r (d.path 0) (d.guard 0) B₀ v₀ z h)
    (hn : (count? q B (gaugeSubgroup j v)
      (marked .old t j B v (fun _ => True))).getD 0 ≠ 0) :
    t = active₂ ∧ EquivalentMarkings j B₀ v₀ B v := by
  rw [slide d hP hj ht hB hr hc hv] at hn
  obtain ⟨y, hy, hm⟩ := occupied hB (good d hP hr 0) (isOpenGaugeCondition_gaugeSubgroup hj hB hv) hn
  obtain ⟨e, g, hg, cut, -⟩ := classify s hj ht hB hr hc hv y hy hm
  exact ⟨e, g, hg.of_le le_top, cut⟩

end Path

omit [BorelSpace X] in
public theorem inactive (d : Opening o P j r q) (hP : P.Regular ⊤) (hj : Smooth ⊤ j)
    {t : TorusAngles} (ht : t ∈ labels₂) (hn : t ≠ active₂)
    {B : Bundle X SpinGaugeGroup} (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hc : charge o B.adjointGaugeBundle = target)
    {v : DiskBundle → SpinGaugeGroup} (hv : IsMark j r B v) :
    (count? q B (gaugeSubgroup j v)
      (marked .old t j B v (fun _ => True))).getD 0 = 0 := by
  obtain ⟨B₀, v₀, z, h, s⟩ := d.seed
  exact Classical.byContradiction (fun hne =>
    hn (identify d hP hj ht hB hr hc hv s hne).1)

omit [BorelSpace X] in
public theorem active (d : Opening o P j r q) (hP : P.Regular ⊤) (hj : Smooth ⊤ j) :
    ∃ (B : Bundle X SpinGaugeGroup) (v : DiskBundle → SpinGaugeGroup),
      B.Regular ⊤ ∧ B.rotationBundle = P ∧ charge o B.adjointGaugeBundle = target ∧ IsMark j r B v ∧
      (count? q B (gaugeSubgroup j v)
        (marked .old active₂ j B v (fun _ => True))).getD 2 = 2 ∧
      ∀ (B' : Bundle X SpinGaugeGroup) (v' : DiskBundle → SpinGaugeGroup),
        B'.Regular ⊤ → B'.rotationBundle = P → charge o B'.adjointGaugeBundle = target → IsMark j r B' v' →
        (count? q B' (gaugeSubgroup j v')
          (marked .old active₂ j B' v' (fun _ => True))).getD 0 ≠ 0 →
        EquivalentMarkings j B v B' v' := by
  obtain ⟨B, v, z, h, s⟩ := d.seed
  refine ⟨B, v, s.good, s.rot, s.charge, s.isMark, ?_,
    fun _ _ hB hr hc hv hn =>
      (identify d hP hj active₂_mem hB hr hc hv s hn).2⟩
  rw [slide d hP hj active₂_mem s.good s.rot s.charge s.isMark]
  have hq := good d hP s.rot 0
  refine degree s hj hq
    (d.guard_iso 0 B B s.good s.rot s.good s.rot h s.gauge z s.sol.1 s.marked.1)
    ((d.isolatedLocusOn B s.good s.rot s.charge).isolatedLocus (Set.mem_univ 0))
    ((marked_path d hP hj active₂_mem s.good s.rot s.charge s.isMark).isolatedLocus
      (Set.left_mem_Icc.mpr zero_le_one)) ?_
  obtain ⟨p, hp, sq⟩ := s.deck.pattern_sq s.gauge
  exact Index.preservesOrientation_of_sectionAction_sq s.good hq s.gauge hp sq

end Yamabe.TorusCap.Marking.OpeningConstruction

end OAI

namespace OAI

public section

namespace Yamabe.TorusCap.Marking

open Yamabe.Manifolds Yamabe.Monopole Yamabe.Clutching.MarkedFillings
open scoped Yamabe.NormedInstances
set_option autoImplicit false
set_option maxSynthPendingDepth 8

open Yamabe.Clutching Yamabe.Fredholm Yamabe.TorusCap.Chambers

venue X (Rn 4)
variable [Boundaryless X] [CompactSpace X]
variable {o : Orientation X} {P : Bundle X SO4} {j : DiskBundle → X} {r : DiskBundle → SO4} {q : Equation X}

omit [BorelSpace X] in
/-- On inactive labels, zero count if defined. -/
theorem Opening.inactive (d : Opening o P j r q) (hP : P.Regular ⊤) (hj : Smooth ⊤ j)
    {t : TorusAngles} (ht : t ∈ labels₂) (hn : t ≠ active₂)
    {B : Bundle X SpinGaugeGroup} (hB : B.Regular ⊤) (hr : B.rotationBundle = P) (hc : charge o B.adjointGaugeBundle = target)
    {v : DiskBundle → SpinGaugeGroup} (hv : IsMark j r B v) :
    (count? q B (gaugeSubgroup j v)
      (marked .old t j B v (fun _ => True))).getD 0 = 0 :=
  OpeningConstruction.inactive d hP hj ht hn hB hr hc hv

omit [BorelSpace X] in
/-- At the active label there's a marking with degree two if defined.
Any marking with defined nonzero count is equivalent to it. -/
theorem Opening.active (d : Opening o P j r q) (hP : P.Regular ⊤) (hj : Smooth ⊤ j) :
    ∃ (B : Bundle X SpinGaugeGroup) (v : DiskBundle → SpinGaugeGroup),
      B.Regular ⊤ ∧ B.rotationBundle = P ∧ charge o B.adjointGaugeBundle = target ∧ IsMark j r B v ∧
      (count? q B (gaugeSubgroup j v)
        (marked .old active₂ j B v (fun _ => True))).getD 2 = 2 ∧
      ∀ (B' : Bundle X SpinGaugeGroup) (v' : DiskBundle → SpinGaugeGroup),
        B'.Regular ⊤ → B'.rotationBundle = P → charge o B'.adjointGaugeBundle = target → IsMark j r B' v' →
        (count? q B' (gaugeSubgroup j v')
          (marked .old active₂ j B' v' (fun _ => True))).getD 0 ≠ 0 →
        EquivalentMarkings j B v B' v' :=
  OpeningConstruction.active d hP hj

end Yamabe.TorusCap.Marking

end

end OAI
