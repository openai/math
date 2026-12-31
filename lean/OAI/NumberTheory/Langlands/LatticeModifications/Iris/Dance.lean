module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Kettle
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Locker

/-!
# Adding a fee

Insertion pulse criterion used in the signed transfer.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open PIT Supply Peak Filter
open scoped Ac

variable {I : Type} {M : Machine I}

def Augments (U : UFrame I) (m : I → Marker) (W A D : I → Tokens) : Prop :=
  Part U m A D ∧ ∀ᶠ i in U.f, CatWords (A i) (W i) (D i)


def Dances (L : Lamps M) {W : I → Tokens} (d : Addition M W) : Prop :=
  ∀ (s : Station I) (B : Kite.Provider M), Anchor s L B →
    d.Normal s.U ∧
    ∀ x m A D, Augments s.U m W A D → Node s x D m →
      (tag s m).admits L (d.action A D) ∧
      ∀ (R : Turret) (P : Chromatic L R) t a b,
        (∀ j c, Protected s B x (P t j c)) →
        Auth s A a → Auth s D b →
        d.Pays (tag s m) (signed P t A a) (signed P t D b)


def Theatre (L : Lamps M) : Prop :=
  ∀ W : I → Tokens, ∃ d : Addition M W, Dances L d

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
