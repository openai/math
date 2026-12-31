module

public import OAI.NumberTheory.Langlands.MaximalCM
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Initial

@[expose] public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}

/-- Coefficient condition (in addition to basic conditions). -/
structure Coeff (d : ProbeData ι S) : Prop extends d.Basic where
  cm_x g i : d.x g i ∈ maximalCM ℂ
  cm_y g j : d.y g j ∈ maximalCM ℂ

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData
