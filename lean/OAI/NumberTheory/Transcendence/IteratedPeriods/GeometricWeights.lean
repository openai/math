module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.GeometricSystemFacts
public import OAI.NumberTheory.Transcendence.Groups.Hodge.ArchTate
public import OAI.NumberTheory.Transcendence.Groups.RSys.GradeTheory
import OAI.NumberTheory.Transcendence.Groups.RSys.WeightsOfReadout
import OAI.NumberTheory.Transcendence.Groups.RSys.Mixed
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.PolarRed
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Gauge
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.GenericReduction
public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar
import OAI.NumberTheory.Transcendence.Proofs.PeriodComparison
import OAI.NumberTheory.Transcendence.PeriodRelations.Proofs.HilbertFunctions
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-! # Weights and polarizations of geometric period systems -/

public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Cell Groups MumfordTate

class GeometricWeightTheory : Prop where
  weighted (K) : (GeometricSystem K).Weighted id
  polarizable {K} {n : Type} [DecidableEq n] [Fintype n] {X : RSys K HT n} {w}
    (hx : GeometricSystem K X) (hw : X.PureWeight id w) :
    X.Polarizable weilParam ((archTate K).linePow (-w))

namespace GeometricSystem

export GeometricWeightTheory (weighted polarizable)

lemma goodWeights [GeometricWeightTheory] {K} {n : Type} [DecidableEq n] [Fintype n]
    {X : RSys K HT n} (hx : GeometricSystem K X) : X.GoodWeights id :=
  (weighted K).weights hx

end GeometricSystem


section

variable [GeometricSystemFacts] [ArchTateTheory] [PeriodRelations.Marked.GenericSources]
  {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n] {X : RSys K HT n}

omit [PeriodRelations.Marked.GenericSources] in
private theorem readable_of_geometricSystem (hx : GeometricSystem K X) :
    (IsNori (algebraMap K ℂ)).Readable ((archRule K).reader _) X := by
  refine RSys.Pred.generate_le ?_ ((tensorClosed_isNori _).readable _) _ _ _ _ hx
  intro _ _ _ _ h
  obtain ⟨_, _, r, rfl⟩ := h.over_base
  exact RSys.Pred.readable_of_reads (r.reads_arch .val) (isNori_gsys ..)

private theorem goodWeights_of_geometricSystem (hx : GeometricSystem K X) : X.GoodWeights id := by
  obtain ⟨_, U, Y, hY, hu, hs⟩ := readable_of_geometricSystem hx
  have hy : Y.Weights id :=
    RSys.Weights.of_reads (PeriodRelations.Marked.GenericSources.has U hu).weights.weights hY
  exact (hy.subquotient hs).goodWeights hx.isMHS

variable [HodgePolar]

private theorem polarizable_of_geometricSystem {w} (hx : GeometricSystem K X) (hw : X.PureWeight id w) :
    X.Polarizable weilParam ((archTate K).linePow (-w)) := by
  obtain ⟨_, U, Y, hY, hu, hs⟩ := readable_of_geometricSystem hx
  obtain ⟨_, _, _, ha, p, hB, hx'⟩ := hs.exists_pure_source hY hw
    (PeriodRelations.Marked.GenericSources.has U hu).weights.weights
  exact (RSys.Polarizable.of_reads
    (PeriodRelations.Adelic.Polarization.polar_nori ((tensorClosed_isNori _).subquotient hu ha) p)
    hB ((reads_archTate .val).linePow _)).subquotient hx'

end

theorem GeometricWeightTheory.of_geometricSources [GeometricSystemFacts] [ArchTateTheory] [PeriodRelations.Marked.GenericSources]
    [HodgePolar] [StructureTheory] : GeometricWeightTheory where
  weighted K := {
    toTensorClosed := GeometricSystem.closed K
    weights _ _ _ _ hx := goodWeights_of_geometricSystem hx
    reductive_pure _ _ _ _ _ hx hw := (polarizable_of_geometricSystem hx hw).reductive
  }
  polarizable := polarizable_of_geometricSystem

theorem GeometricWeightTheory.holds : GeometricWeightTheory :=
  @GeometricWeightTheory.of_geometricSources GeometricSystemFacts.holds ArchTateTheory.assembled
    PeriodRelations.Marked.GenericSources.holds HodgePolar.assembled StructureTheory.assembled

end OAI.NumberTheory.Transcendence.IteratedPeriods
