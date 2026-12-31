module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Watch.SeedProof
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness

/-!
# Visibility from scalar level
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

theorem visibilityAPI [HaveTiltTrick] [ScalarLevelAPI]
    [KernelAPI] [SetupAPI] [SpecializationAPI] [RecoveryAPI] [EvalRank] [SpCylAPI] :
    VisibilityAPI where
  seed B _ _ {_} _ _ _ _ _ D cover := by
    obtain ⟨_,l,full,phase⟩ := (ScalarLevelAPI.level B).exists_witness
    have setup := phase.jetSetup
    apply Watch.Hub.seed (l := l)
    exact ⟨cover,
      ⟨setup,setup.specializationLaws full,setup.good.sectionLaws,setup.good.sample.action,
        RecoveryAPI.recovery setup.tape setup.label⟩,
      fun p => ⟨setup.tape,setup.label, phase.subset (Set.mem_univ p),
        phase.localAt (Set.mem_univ p)⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
