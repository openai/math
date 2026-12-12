module

public import OAI.Yamabe.Fredholm.ClosedEquations
public import OAI.Yamabe.Degree.ComplexDegree
public import OAI.Yamabe.Polarization.SobolevSpaces
import OAI.Yamabe.Polarization.GaugeSymbol
import OAI.Yamabe.Fredholm.RestrictedGaugeGroup
import OAI.Yamabe.Gauge.MonopoleMap
import OAI.Yamabe.Monopole.FamilyDef
import OAI.Yamabe.Degree.GaugeDegree
import OAI.Yamabe.Fredholm.SobolevIsolation
import OAI.Yamabe.Fredholm.MonopoleCount

/-!
The orientation from a complex symbol defines a signed count on a closed manifold. The
count is additive over disjoint solution regions.
-/

namespace OAI

set_option maxSynthPendingDepth 8

noncomputable section
public section

namespace Yamabe.Fredholm

open Manifolds Sobolev Gauge Monopole Polarization
open Yamabe.Index.GaugeSign (SymbolAction)
open scoped Yamabe.NormedInstances

venues X E
variable [DimensionLEFour E] [Boundaryless X] [CompactSpace X]

open scoped Classical in
/-- Signed closed count with bundle J data. As with `Fredholm.count?`, for
good data on islands; default 0 if that absolute count is undefined in
that setting. -/
def signedCount (q : Equation X) (B : Bundle X SpinGaugeGroup) (S : GaugeCondition X)
    (W : Configuration X → Prop) (p : X → SymbolAction) : ℤ :=
  if h : Fact (B.Regular ⊤) ∧ IsPolarization B p then
    letI := h.1
    Degree.complexDegree (cutConfigurationAction B S) (cutOutputRepresentation B S) (monopoleMap B q gaugeOrder) (sobolevLocus q B S W)
      (h.2.gaugeStructure (gaugeOrder+2)) (h.2.fieldStructure (gaugeOrder+1)) (h.2.equationStructure gaugeOrder)
  else 0

variable {q : Equation X} {B : Bundle X SpinGaugeGroup} {S S' : GaugeCondition X}
  {W : Configuration X → Prop} {p : X → SymbolAction}

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem signedCount_eq_raw [hg : Fact (B.Regular ⊤)] (hp : IsPolarization B p) :
    signedCount q B S W p = Degree.complexDegree (cutConfigurationAction B S) (cutOutputRepresentation B S) (monopoleMap B q gaugeOrder) (sobolevLocus q B S W)
      (hp.gaugeStructure (gaugeOrder+2)) (hp.fieldStructure (gaugeOrder+1)) (hp.equationStructure gaugeOrder) := by
  rw [signedCount, dite_eq_left (And.intro hg hp)]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem ksymbol_cut [Fact (B.Regular ⊤)] (hq : q.RegularBackground B.rotationBundle)
    (S : GaugeCondition X) (hp : IsPolarization B p) :
    Degree.EssentiallyComplexSymbol (cutConfigurationAction B S) (monopoleMap B q gaugeOrder)
      (hp.gaugeStructure (gaugeOrder+2)) (hp.fieldStructure (gaugeOrder+1)) (hp.equationStructure gaugeOrder) := by
  intro x
  rw [lin_cut]
  exact hp.equation_complex_symbol hq gaugeOrder x

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem signedCount_congr_cut (hB : B.Regular ⊤) (hS : IsOpenGaugeCondition B S)
    (hS' : IsOpenGaugeCondition B S')
    (hp : IsPolarization B p) (he : ∀ g, B.Gauge B ⊤ g → (g ∈ S ↔ g ∈ S')) :
    signedCount q B S W p = signedCount q B S' W p := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  rw [signedCount_eq_raw hp, signedCount_eq_raw hp]
  unfold sobolevLocus cutConfigurationAction cutOutputRepresentation
  rw [cutSubgroup_congr hS hS' he]

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
theorem signedCount_congr {W' : Configuration X → Prop} (hB : B.Regular ⊤)
    (hp : IsPolarization B p) (he : ∀ c, SolutionSet q B c → (W c ↔ W' c)) :
    signedCount q B S W p = signedCount q B S W' p := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  rw [signedCount_eq_raw hp, signedCount_eq_raw hp, sobolevLocus_congr he]

omit [MeasurableSpace X] [BorelSpace X] in
theorem signedCount_natAbs (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hS : IsOpenGaugeCondition B S)
    (hp : IsPolarization B p) (hI : IsolatedLocus q B S W) :
    (signedCount q B S W p).natAbs = (count? q B S W).getD 0 := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  rw [signedCount_eq_raw hp, count?_eq_raw hq hS]
  exact Degree.complexDegree_natAbs (hI.sobolev_isolatedLocus hq hS) (ksymbol_cut hq S hp)

omit [MeasurableSpace X] [BorelSpace X] in
/-- Signed additivity for a partition of an island into islands. -/
theorem signedCount_partition (hB : B.Regular ⊤) (hq : q.RegularBackground B.rotationBundle)
    (hS : IsOpenGaugeCondition B S)
    (hp : IsPolarization B p) (hI : IsolatedLocus q B S W)
    {ι : Type} (U : ι → Configuration X → Prop) (hu : ∀ i, IsolatedLocus q B S (U i))
    (hd : ∀ c, SolutionSet q B c → ∀ i j, U i c → U j c → i = j)
    (he : ∀ c, SolutionSet q B c → (W c ↔ ∃ i, U i c)) :
    signedCount q B S W p = ∑ᶠ i, signedCount q B S (U i) p := by
  have : Fact (B.Regular ⊤) := ⟨hB⟩
  simp_rw [signedCount_eq_raw hp]
  refine Degree.complexDegree_partition (hI.sobolev_isolatedLocus hq hS) (ksymbol_cut hq S hp) _
    (fun i => (hu i).sobolev_isolatedLocus hq hS) ?_ (sobolevLocus_iUnion U he)
  intro i j hij
  exact sobolevLocus_disjoint hS (hu i).stable
    fun c hc hi hj => hij (hd c hc _ _ hi hj)

end Yamabe.Fredholm

end

end

end OAI
