module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

/-!
# Slit credential for a widening: a central scalar with prescribed kernel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J} [Serre.Available.{0}]

abbrev Endo (C : Ac.{0}) := AT (AF.id C) (AF.id C)

abbrev array (P : PairYears K S) (U : UFrame I) :=
  U.ranked (fun i => (P.lamp i).H.C)

/-- An endomorphism of the step identity induced by yearly scalars
whose kernels on wires are the kernels of reduction. -/
def Fin (P : PairYears K S) (U : UFrame I) (s : P.Slides) (a : Endo (P.array U).cat) : Prop :=
  ∃ b : ∀ i, Endo (P.lamp i).H.C,
    (∀ X h, a.app ((P.array U).obj X h) = (P.array U).map _ _ (fun i => (b i).app (X i))) ∧
    ∀ᶠ i in U.f, ∀ X,
      (((b i).app ((P.lamp i).eye.eval X)) : Mor ((P.lamp i).eye.eval X) _).ker =
        ((s i).down X).ker

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears
