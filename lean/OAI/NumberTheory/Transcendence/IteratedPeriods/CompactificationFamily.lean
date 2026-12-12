module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.AffineCompactification
public import OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily

/-! # Cohomology families of affine compactifications -/

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

/-- The proper scheme family of the boundary cube in the middle degree. -/
public noncomputable abbrev AffineCompactification.family {ι : Type}
    {B : RationalPrincipalOpen ι} (M : AffineCompactification B.R) : CohomologyFamily B :=
  ⟨M.cell, M.d, M.cell_smooth, M.cell_projective⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
