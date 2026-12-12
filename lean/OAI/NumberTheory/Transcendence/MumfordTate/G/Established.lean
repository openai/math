module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.FinalDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.D.Claim
public import OAI.NumberTheory.Transcendence.MumfordTate.E.CommonDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.F.Coverage
import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable

/-!
# Assembly of comparison from geometric and measurement theorems
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.G

structure Established (geo : GeoPred) (t : Sys ⊥ Unit) : Prop
    extends RealGeo geo t where
  measuredB : M.Measures geo t B.BAppend
  measuredF : M.Measures geo t (F.Coverage pPhi)

lemma Established.measures {geo t} (h : Established geo t) :
    M.Measures geo t M.trivialAppend :=
  h.measuredF.trivial

def EstablishedInputs : Prop :=
  ∀ geo t, Established geo t → Inputs geo t pPhi ∧ F.GoodEtaleAll geo

def EstablishedComparison : Prop :=
  ∀ geo t, Established geo t → ComparisonAll geo

def EstablishedResults : Prop :=
  ∀ geo t, Established geo t → Results geo t

def EstablishedHeight : Prop :=
  ∀ geo t, Established geo t → HeightAll geo

def EstablishedTheorem : Prop :=
  ∀ geo t, Established geo t → Final geo t


lemma RealGeo.fixedVector {geo t} (hr : RealGeo geo t) (hB : B.Fixed)
    (hm : M.Measures geo t B.BAppend) :
    FixedVectorAll geo :=
  hB _ _ hr.toGeoClosed hr.etTate hm hr.tateSquare (fun X => hr.deRham X)

theorem EstablishedInputs.assemblyStep (hG : RealGeoTheorem) (hB : B.Fixed)
    (hD : D.Claim) (hE : E.CommonTheorem) (hF : F.Theorem) :
    EstablishedInputs := by
  intro geo t h
  have hg := hG _ _ h.toRealGeo
  obtain ⟨he, hf⟩ := hF _ _ _ hg h.measuredF
  exact ⟨{
    toGeometry := hg
    commonEt := hE _ _ h.toGeoClosed h.measures
    kernel := (hD _ _ h.toGeoClosed h.measures).1
    fixedVector := h.toRealGeo.fixedVector hB h.measuredB
    traceAgreement := hf
  }, he⟩

theorem EstablishedComparison.assemblyStep (hi : EstablishedInputs) (hc : CoreTheorem) :
    EstablishedComparison :=
  fun _ _ h => hc _ _ _ (hi _ _ h).1

theorem EstablishedResults.assemblyStep (hc : EstablishedComparison) (hr : ResultsTheorem) :
    EstablishedResults :=
  fun _ _ h => hr _ _ h.toBasic (hc _ _ h)

lemma periodStabilityAll {geo} (hc : ComparisonAll geo) :
    PeriodStabilityAll geo := by
  intro K _ _ _ _ X hx U hu hs
  exact ((hc X hx).isSub_of_et ⟨2, Nat.prime_two⟩ hu (hs _)).defined_dR


theorem EstablishedHeight.assemblyStep (hc : EstablishedComparison)
    (hD : D.Claim) (hh : HeightClaim) :
    EstablishedHeight :=
  fun _ _ h => hh _ h.toGeoClosed (hD _ _ h.toGeoClosed h.measures).2.1
    (periodStabilityAll (hc _ _ h))

theorem EstablishedTheorem.assemblyStep (hi : EstablishedInputs)
    (hr : EstablishedResults) (hh : EstablishedHeight) (hf : F.ClassTheorem) :
    EstablishedTheorem := by
  intro geo t h
  obtain ⟨hi', he⟩ := hi _ _ h
  have r := hr _ _ h
  exact {
    h.toRealGeo, hi' with
    toResults := r
    height := hh _ _ h
    goodEtale := he
    classes := hf _ _ _ hi' r.comparison
  }

end OAI.NumberTheory.Transcendence.MumfordTate.G
