module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootUP
public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Seam
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Stencil

/-!
# Common carrier of measurement and emission comparisons
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply Travel
open scoped Ac

variable (K : Ac.{0}) [Tensor K] [Serre.Available.{0}]

abbrev orth (F : Face) := Lab.orthant F

/-- Basic depot syntax. -/
structure Depot where
  fleet {I : Type} {S : Theme I} (U : UFrame I) (x : Years K S) : Cabin orth S.Records
  send {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
    {b : U.Branch V} {x : Years K S} {y : Years K T} (k : Shift x b y) :
    Port (fleet U x).tram (fleet V y).tram
  twice {I J : Type} {S : Theme I} {U : UFrame I} {V : UFrame J}
    (x : Years K S) (f : V.Reindex U) :
    Port (fleet U x).tram (fleet V (x.pull f)).tram
  sample {I L : Type} {J : L → Type} {S : Theme I}
    {U : UFrame I} {V : ∀ i, UFrame (J i)} {W : UFrame L}
    (x : Years K S) (π : (W.bind V).Reindex U) :
    Travel.Probe (fleet U x).tram
      (cabinUP W fun i => fleet (V i) (x.pull (fun j => π ⟨i,j⟩)))

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
