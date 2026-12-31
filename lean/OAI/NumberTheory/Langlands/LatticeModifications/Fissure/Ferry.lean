module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine.Mult

/-! # Crossing with either orientation

In statements with an "active" and a "passive" variable, we formulate
mixed-packet conclusions in either order of the two factors. We always
list the active variable first; `rev = true` means to put its value on
the right.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure

open PIT
open scoped Ac

variable {I : Type} {M : Machine I} {i : I}

@[reducible]
def ferry (a b : Pkt (M.N i) Grade) : Bool → Pkt (M.N i) Grade
  | false => a.mul b
  | true => b.mul a

variable (M i) in
def ferrule (a b : Pkt (M.N i) Grade) :
    (rev : Bool) → Mor (M.wire i a ⊗ₒ M.wire i b) (M.wire i (ferry a b rev))
  | false => M.mult i a b
  | true => (tBraid _ _).hom ≫ₐ M.mult i b a

@[reducible]
def mixed (a b : Batch M.N) (rev : Bool) : Batch M.N :=
  fun _ => ferry (a _) (b _) rev

variable (M) in
abbrev mix (a b : Batch M.N) (rev : Bool) (i : I) :
    Mor (M.value a i ⊗ₒ M.value b i) (M.value (mixed a b rev) i) :=
  ferrule M i (a i) (b i) rev

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
