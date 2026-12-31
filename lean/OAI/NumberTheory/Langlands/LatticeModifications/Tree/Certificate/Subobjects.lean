module

public import Mathlib.Data.Finset.Lattice.Fold
public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Stencil
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Language of finite rows and relation subobjects
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate

open scoped Ac

variable {V : Ac.{0}} {I J M : Type} [Finite I] [Finite J] {A B : V}

abbrev Wires (I : Type) [Finite I] (A : V) :=
  bipro (fun _ : I => A)

/-- Finite row. -/
def matrix (r : M → Mor A B) (m : I → M) : Mor (Wires I A) B :=
  bipro.desc (fun i => r (m i))

/-- Gather wires into another finite row; fold repeated columns by
addition. -/
def gather (A : V) (f : I → J) : Mor (Wires I A) (Wires J A) :=
  bipro.desc (fun i => bipro.incl (fun _ => A) (f i))

variable [Abel V]

/-- One-edge finite kernel, gathered into ambient finite set d by labels. -/
def Elementary (s : Stencil A M) (d : Finset M) (T : Sb (Wires d A)) : Prop :=
  ∃ (l : s.L) (J : Type) (_ : Finite J) (k : J → (s.line l).I) (f : J → d),
    (∀ j, (s.line l).index (k j) = f j) ∧
    T = (gather A f).push (matrix (s.line l).row k).ker

/-- Pass to larger finite row (folding repeated columns), take a sum
of finitely many one-edge relations, pull back. -/
def Generated (s : Stencil A M) (m : I → M) (U : Sb (Wires I A)) : Prop :=
  ∃ (d : Finset M) (f : I → d), (∀ i, m i = f i) ∧
    ∃ ts : Finset (Sb (Wires d A)), (∀ T ∈ ts, Elementary s d T) ∧
      U = (gather A f).pull (ts.sup id)

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Certificate
