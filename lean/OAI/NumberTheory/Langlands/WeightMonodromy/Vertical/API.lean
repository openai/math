module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Rich
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Congr
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Rep
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.GeoFrobenius
public import OAI.NumberTheory.Langlands.SampleSet

/-!
# Vertical scene API

Claim of rich incidence scenes for congruences of Galois rows and unramified test places.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

variable {F : Type} [Field F] [NumberField F]

/-- Board with usual degree, arithmetic Frobenius, and omitted mass. -/
noncomputable def galBoard (congr : ℕ → AbsGal F → AbsGal F → Prop) (T : Set (FinPlace F)) :
    Board (AbsGal F) (FinPlace F) where
  congr := congr
  logQ v := Real.log v.q
  frob v := v.aFrob
  degreeOne := {v | v.q = v.p.val}
  missing := missingMass
  tests := T

/-- Row constraints for tests. Unramified at all places over the test rational prime. -/
structure Fit {K : Type} [NormedField K] (R : Rows (AbsGal F) K) (T : Set (FinPlace F)) :
    Prop where
  finite : T.Finite
  nonempty : T.Nonempty
  ram : R.rep.FinitelyRamified
  good : ∀ v ∈ T, ∀ w : FinPlace F, w.p.val = v.p.val →
    w.absRamIdx = 1 ∧ R.rep.UnramifiedAt w

/-- Vertical incidence input of P7 constituents. -/
structure API : Prop where
  rich {F K K' : Type} [Field F] [NumberField F]
      [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      [NontriviallyNormedField K'] [LocalFld K'] [IsUltrametricDist K']
      {R : Rows (AbsGal F) K} {R' : Rows (AbsGal F) K'} {T : Set (FinPlace F)} :
    Fit R T → Fit R' T →
    (galBoard (fun n x y => R.Congr n x y ∧ R'.Congr n x y) T).Rich

theorem API.rich_one (a : API)
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {R : Rows (AbsGal F) K} {T : Set (FinPlace F)} (h : Fit R T) :
    (galBoard R.Congr T).Rich := by
  simpa using a.rich h h

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
