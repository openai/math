module

public import OAI.Yamabe.RoundObstruction.CountedEndpoint
public import OAI.Yamabe.Monopole.FamilyDef
public import OAI.Yamabe.Degree.EquationIsomorphism
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Monopole.SpinOriented
import OAI.Yamabe.Degree.IsomorphismInvariance
import OAI.Yamabe.Fredholm.MonopoleCount
import OAI.Yamabe.Fredholm.RestrictedGaugeGroup
import OAI.Yamabe.Gauge.MonopoleMap
import OAI.Yamabe.Degree.GaugeDegree
import OAI.Yamabe.Fredholm.SobolevIsolation
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Solder.OrientationRegularity

/-!
# Sobolev formulation of the endpoint hypotheses

A smooth endpoint gives a Sobolev count. If the final equation has no solutions at or below the
target charge, its absolute degree is zero.
-/

namespace OAI

set_option maxSynthPendingDepth 8

public section

namespace Yamabe.RoundObstruction

open Set Manifolds Monopole Fredholm Clutching Gauge
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
variable {o : Orientation X} {P : Bundle X SO4} {q : Equation X} {n : ℕ}

namespace CountedEndpoint

omit [BorelSpace X] [ConnectedSpace X] [Boundaryless X] in
theorem solder (w : CountedEndpoint o P q n) : P.SmoothSolder ⊤ q.solderForm :=
  fun x => w.regularBackground.solder x (mem_univ x)

omit [BorelSpace X] [ConnectedSpace X] [Boundaryless X] in
theorem regularOrientation (w : CountedEndpoint o P q n) : o.Regular :=
  w.orientation ▸ w.solder.orient

omit [BorelSpace X] [ConnectedSpace X] in
/-- Pass to Sobolev spaces. -/
theorem sobolevEndpoint (w : CountedEndpoint o P q n) : SobolevEndpoint o P q n := {
  counted := by
    obtain ⟨B, hB, rot, k, isolated, integ, count⟩ := w.counted
    subst P
    have : Fact (B.Regular ⊤) := ⟨hB⟩
    obtain ⟨glob, ori⟩ := (integrality_iff_monopoleMap w.regularBackground).1 integ
    refine ⟨B, ⟨hB⟩, rfl, k, glob, ori, ?_, ?_⟩
    · rw [← sobolevLocus_true w.regularBackground univ]
      exact monopole_isolatedLocus w.regularBackground isolated
    · rw [← sobolevLocus_true w.regularBackground univ, ← count_eq_monopoleMap w.regularBackground integ isolated]
      exact count
  noLowerSolutions B hB rot k x hx := by
    subst P
    have h : x ∈ sobolevLocus q B univ (fun _ => True) := by
      rw [sobolevLocus_true w.regularBackground]
      exact hx
    obtain ⟨z, hz, _⟩ := h
    exact w.noLowerSolutions B hB.out rfl k z hz.1 hz.2 }

omit [BorelSpace X] [ConnectedSpace X] in
/-- Given a path of equations with a counted initial endpoint and no
solutions at or below target charge at the end, observe that the
final equation satisfies the endpoint hypotheses with degree zero. -/
theorem count_zero_of_no_solutions {f : ℝ → Equation X} (w : CountedEndpoint o P (f 0) n)
    (hf : Equation.RegularFamily P f)
    (ho : (f 1).solderForm.orient = o)
    (hc : ∃ C : ℝ, 1 ≤ C ∧ ∀ x, (f 1).Coercive C x)
    (he : ∀ B : Bundle X SpinGaugeGroup, B.Regular ⊤ → B.rotationBundle = P → charge o B.adjointGaugeBundle ≤ target →
      ∀ z : Configuration X, B.SmoothConfig ⊤ z → (f 1).operator B z ≠ 0) :
    CountedEndpoint o P (f 1) 0 := by
  have g := hf.apply 1 w.regularBundle
  refine ⟨w.regularBundle, g, ho, hc, ?_, fun B hB rot k => he B hB rot k.le⟩
  obtain ⟨B, hB, rot, k, _, integ, _⟩ := w.counted
  subst P
  have e (z) (hz : SolutionSet (f 1) B z) : ¬ True :=
    fun _ => he B hB rfl k.le z hz.1 hz.2
  exact ⟨B, hB, rfl, k, IsolatedLocus.empty e,
    (integrality_homotopy hB hf isPreconnected_univ (mem_univ 0) (mem_univ 1) univ).1 integ,
    count_empty hB g (.univ _) e⟩

end CountedEndpoint

venue Y (Rn 4)
variable [CompactSpace Y] [ConnectedSpace Y] [Boundaryless Y]

omit [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X] [Boundaryless X] [MeasurableSpace Y] [BorelSpace Y] [ConnectedSpace Y] in
/-- Transfer a total degree along an isomorphism of gauge problems. -/
theorem SobolevDegree.map {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] (h : SobolevDegree q B n)
    {r : Equation Y} {C : Bundle Y SpinGaugeGroup} [Fact (C.Regular ⊤)] (hr : r.RegularBackground C.rotationBundle)
    (e : Degree.EquationIso (configurationAction B (gaugeOrder+1)) (outputRepresentation B gaugeOrder) (monopoleMap B q gaugeOrder)
      (configurationAction C (gaugeOrder+1)) (outputRepresentation C gaugeOrder) (monopoleMap C r gaugeOrder)) :
    SobolevDegree r C n := by
  have m (x) : x ∈ {x | monopoleMap B q gaugeOrder x = 0} ↔ e.domainEquiv x ∈ {y | monopoleMap C r gaugeOrder y = 0} := by
    simp [← e.map_f]
  have g := monopoleMap_index hr
  have g' := (e.global_iff h.fredholm.aGood g.aGood h.fredholm.bGood g.bGood).1 h.fredholm
  exact ⟨g', (e.orientable_iff h.fredholm g').1 h.orientable, (e.isolatedLocus_iff m).1 h.isolatedLocus,
    (e.absoluteDegree_eq h.fredholm g' h.orientable h.isolatedLocus m).symm.trans h.degree⟩

end Yamabe.RoundObstruction

end

end OAI
