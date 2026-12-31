module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.DefectTheorem.DefectAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Defect.Sum

/-! Proof of the square defect estimate. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse

theorem defectTheorem : DefectTheorem := by
  constructor
  intro C D E _ A P p e F Q r Y K send ex sf charge hk bound vanish rule
    G M R i j k l fac δ φ cm cr low high
  exact Defect.sum_estimate ⟨charge, hk, bound⟩ i j k l fac cm cr low high
    (Defect.account send vanish ex sf rule)

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse
