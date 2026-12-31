module

public import OAI.NumberTheory.Langlands.LatticeModifications.LoftLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Portal

/-! Laws of the marker orientation. -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E]
  [ChowBM k] [Biv (Space k)] [GradeLaw (Space k)]
  [MarkProper p k n E] [MarkerProper p k n E]
  [JetOrientation p k n E] [JetOrientationLaws p k n E]
  [JetHomotopy p k n E] [JetCalibration p k n E]
  [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
  [MarkerOrientation p k n E] [LoftLaw p k n E]

lemma markerOrientationLaws : MarkerOrientationLaws p k n E where
  calibrated r h := calibrated r h (portal_rep r h)
  base r h q e := by
    subst e
    exact orient_base r (h.comp q) r h (portal_rep r h) q rfl _ rfl rfl _

end OAI.NumberTheory.Langlands.LatticeModifications
