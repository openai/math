module

public import OAI.NumberTheory.Langlands.LatticeModifications.EmissionDispatch

/-!
# Direct sending into a family

After dispatch, sample from the receiver into a family of component
stops. This abstract syntax allows varying the endpoint in comparisons,
as well as endpoints not at length-film terminals.

We infer component years and records by slicing (rather than specifying
them again and checking equalities); the assembly must be literal.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot

open Supply Travel _root_.CategoryTheory
open scoped Ac

variable {I J L : Type} {H : L → Type}
  {U : UFrame I} {V : UFrame J} {W : UFrame L} {Z : ∀ i, UFrame (H i)}
  {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {S : Theme I} {T : Theme J}

variable (D : Depot K)

abbrev crowd (y : Years K T) (π : (W.bind Z).Reindex V) (g : Face) (n : T.Records) :
    Lab.Catalog W (orth g) :=
  Lab.Catalog.family W fun i =>
    (D.fleet (Z i) (y.pull (fun j => π ⟨i,j⟩))).hall g (fun j => n (π ⟨i,j⟩))

abbrev scan (y : Years K T) (π : (W.bind Z).Reindex V) (g : Face) (n : T.Records) :
    ((D.fleet V y).hall g n).C ⟶ (D.crowd y π g n).book.C :=
  (D.sample y π).move g n (fun i j => n (π ⟨i,j⟩))

variable {x : Years K S} {y : Years K T} {b : U.Branch V}

/-- Direct specialization. -/
def sendOff (k : Shift x b y) (B : T.Patch) (π : (W.bind Z).Reindex V)
    (g F : Face) (i : S.Pad U) (j : T.Pad V) :
    (D.hub x g i).C ⟶ (D.crowd y π g j.data).book.C :=
  D.dispatch k B g F i j ≫ D.scan y π g j.data

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Depot
