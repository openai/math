module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Stencil
public import OAI.NumberTheory.Langlands.AcBasic
public import Mathlib.Data.Finsupp.Basic

/-!
# Finite relations on a tree: notation

A relation on a finite set of columns may be recorded by maps
from a common source to each wire. For instance, take as common
source the kernel itself. Fold columns as needed by addition,
thus recording a finitely supported vector.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

variable {V : Ac.{0}} {A B C X Y Z : V} {M N : Type}

abbrev Vec (M : Type) (Y A : V) := M →₀ Mor Y A

/-- Compose against a row (sum over the support). -/
def dot (r : M → Mor A B) : Vec M Y A →+ Mor Y B :=
  Finsupp.liftAddHom (fun m => Mor.postHom (r m))

/-- Precompose each entry. -/
def restrict (p : Mor Z Y) : Vec M Y A →+ Vec M Z A :=
  Finsupp.mapRange.addMonoidHom (Mor.preHom p)

/-- Postcompose each entry. -/
def send (q : Mor A B) : Vec M Y A →+ Vec M Y B :=
  Finsupp.mapRange.addMonoidHom (Mor.postHom q)

/-- Transport across columns; sum entries in case of coincidence. -/
def fold (i : M → N) : Vec M Y A →+ Vec N Y A :=
  Finsupp.mapDomain.addMonoidHom i

/-- Relation on a finite part of one line. -/
def Basic (s : Stencil A M) (v : Vec M Y A) : Prop :=
  ∃ l w, dot (s.line l).row w = (0 : Mor Y _) ∧ v = fold (s.line l).index w

/-- Sum of finitely many elementary relations; this permits going to
larger finite sets of columns (with cancellations). -/
def Certified (s : Stencil A M) (v : Vec M Y A) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → Vec M Y A), (∀ i, Basic s (w i)) ∧ v = ∑ i, w i

variable [Abel V] [Measured V]

/-- Certified after precomposition by some map of arbitrarily small
cokernel. -/
def Approx (s : Stencil A M) (v : Vec M Y A) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (Z : V) (p : Mor Z Y), len V p.range.quot < ε ∧ Certified s (restrict p v)

/-- Presentation by elementary relations.

* The row generates.
* A relation on finitely many columns is precisely the same as a vector
  with arbitrarily good certificates.
* Factorization through the row is equivalent to killing the elementary
  relations. (Redundant in a complete target.) -/
structure Exact (s : Stencil A M) (r : M → Mor A B) : Prop where
  generates : Generates r
  kernel_iff {Y : V} (v : Vec M Y A) : dot r v = 0 ↔ Approx s v
  factors_iff {C : V} (u : M → Mor A C) :
    Factors r u ↔ ∀ {Y} (v : Vec M Y A), Basic s v → dot u v = 0

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
