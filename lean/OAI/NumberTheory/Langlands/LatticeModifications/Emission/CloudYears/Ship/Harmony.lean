module
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Ship
import OAI.NumberTheory.Langlands.Reservoir.River.SyncSlide
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Summer


namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears.Ship
open Years Supply PIT Reservoir DG
variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {A : I → Cloud}
      [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0, 0}]
      [Serre.Available.{0}] [SummerLaw]
      {x : CloudYears K S A} {U : UFrame I} {F : Face} {m : S.Records}

public lemma harmonize [SpanLaw] [DayLaw] [SealLaw] (h : x.Ship U F m) :
    h.Harmonious := by
  intro d w e
  apply River.sync_dslide
  obtain ⟨_, _, b⟩ := h.both d w
  exact (x.spans U e).dslide_actor b .direct

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears.Ship
