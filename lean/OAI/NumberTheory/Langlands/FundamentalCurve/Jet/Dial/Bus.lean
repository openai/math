module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Parallel placements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {ι : Type} [Fintype ι]

/-- Direct sum (canonical generic frame). -/
@[implicit_reducible]
def bus (X : ι → R.Bundle) : R.Bundle where
  obj := bipro (fun i => (X i).obj)
  gen := R.η (bipro (fun i => (X i).obj))
  iso := .refl _
  isBundle := by
    refine ⟨fun T f hf => bipro.ext_in (fun i => ?_)⟩
    rw [Mor.zero_seq]
    apply IsBundle.detect
    rw [AF.map_seq, hf, Mor.zero_seq]

/-- Swap the left two factors. -/
def twist {C : Ac} [Tensor C] (X Y Z : C) : IsoA (X ⊗ₒ Y ⊗ₒ Z) (Y ⊗ₒ X ⊗ₒ Z) :=
  (tAssoc X Y Z).symm.trans
    (((tBraid X Y).tensor (.refl Z)).trans (tAssoc Y X Z))

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
