module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

/-!
# Wiring a packet and a spectator

A useful raw form of rebracketing an auxiliary spectator into each
term, possibly through an arbitrary auxiliary isomorphism.
We will use this to recognize literal preservation of cuts through
such operations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

variable {I : Type} (M : Machine I) (i : I)

/-- Action on one term. -/
def Machine.turn (a) (x y : Atom (M.N i) Grade) (h : x.g = y.g)
    (d : IsoA (x.aux ⊗ₒ a) y.aux) :
    Mor (M.base i x ⊗ₒ a) (M.base i y) :=
  (tAssoc _ _ _).hom ≫ₐ x.aux ◁ₐ (tBraid _ _).hom ≫ₐ
    (tAssoc _ _ _).inv ≫ₐ d.hom ▷ₐ _ ≫ₐ
      y.aux ◁ₐ ((congrArg (M.R i).v h).rec (aid _) :
        Mor ((M.R i).v x.g) ((M.R i).v y.g))

/-- Permute terms and turn each. -/
def Machine.Rewinds (p q : Pkt (M.N i) Grade) (a : M.N i)
    (k : Mor (M.wire i p ⊗ₒ a) (M.wire i q)) :=
  ∃ e : p.idx ≃ q.idx, ∀ j, ∃ h d,
    M.into i p j ▷ₐ a ≫ₐ k =
      M.turn i a (p.term j) (q.term (e j)) h d ≫ₐ M.into i q (e j)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
