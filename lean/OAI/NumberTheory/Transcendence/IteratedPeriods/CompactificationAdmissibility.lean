module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.CompactificationFamily
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BoundaryDiskTests
public import OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily

/-!
# Monodromy admissibility for cohomology families of affine compactifications
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

/-- For the variation of an affine compactification in a de Rham frame and moving Betti
coordinates: admissibility (all disk tests, including at infinity). -/
def CompactificationAdmissibility : Prop :=
  ∀ {ι : Type} [Fintype ι] {B : RationalPrincipalOpen ι} (M : AffineCompactification B.R)
    {n : Type} [DecidableEq n] [Fintype n] (e : M.family.Frame n)
    {T : Type} [TopologicalSpace T] {p : C(T,B.domain)} (s : M.family.Sheet n p),
      AdmissibleOnDisks (fun t => (p t).val) (fun t => M.family.realization e (s.b t))

end OAI.NumberTheory.Transcendence.IteratedPeriods
