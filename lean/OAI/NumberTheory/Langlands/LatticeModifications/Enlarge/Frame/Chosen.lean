module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Frame.Open
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Ink

/-!
# Annual matching of values exposed

Expose the actual witnesses used in `Open`. In particular, to
identify displayed values on old edges use `Frame.matching`,
giving isomorphisms by `Easel.tint`. (Rather than choosing
a priori arbitrary witnesses of the existence assertion
in `Frame.good`.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open PIT Supply Emission Filter
open scoped Ac
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Bonus.Port K T}

namespace Frame

variable (F : Frame P) (b : Boosts P)

theorem works (a : P.Valid) (h : F.Sound) : (F.easel b).Works := by
  constructor
  · intro x y e p _ _
    exact Eventually.of_forall fun i => (of_stroke F b e p i).symm
  · intro x y e p q f _ _ _ _
    exact (stroke_natural F a h e f).mono fun _ => Eq.symm

def matching (a : P.Valid) (h : F.Sound) : (F.bore b).Matches :=
  (F.easel b).matchesOld (fun x p l => h.bounded x p l) (F.works b a h)

end Frame

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
