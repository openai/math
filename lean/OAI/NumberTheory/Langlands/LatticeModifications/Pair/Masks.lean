module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed

/-!
# Data for a pairing

P4 `pair:datum` and `pair:composite`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] {s t : GridShape}
variable {L : Layout S s} {M : Layout S t}
variable {b : S}

/-- Explicit mask kernel data. The register `b` usually corresponds to a partition. -/
abbrev Masks (L : Layout S s) (M : Layout S t) (b : S) :=
  ∀ i j, Sb (L.wire i ⊗ₒ M.wire j ⊗ₒ b)

def Masks.swap (U : Masks L M b) : Masks M L b :=
  fun j i => (cross _ _ _).hom.pull (U i j)

variable {C : TriCat.{0}} {E : Ac.{0}} {G : Grid s C E}

/-- Arrow into an amplified partial quotient. -/
def Seed.composite {Y : S} (x : Seed L G) (q : Program Y)
    {T : C.ac} (f : Mor (x.w (q.wire ⊗ₒ b)) T) :
    Mor (x.w (q.cut.obj ⊗ₒ b)) T :=
  x.w.map (q.cut.incl ▷ₐ b) ≫ₐ f

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
