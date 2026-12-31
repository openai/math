module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Shared

/-!
# Concord interface

Two evaluations of an arrow into a generator on a joint test:
domestic and full. This is the arbitrary-rank analogue of
`Unity`, but **not** requiring an isomorphism of functors.
Instead we ask for agreement about positive readings:
the evaluations are to agree whether they present a specified
monic arrow, up to source isomorphism.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG Emission PIT Supply Licence FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T) (s : ℕ → ℕ)

/-- Agreement about positive readings. The condition on `g` is monicity
against endomorphisms of its source, rather than full monicity. -/
def Concord : Prop :=
  ∀ (Y : Mint P.heart), Y.Good 1 →
    ∀ π, (stock P π).Arsenal s →
      ∀ (m : Seal.Mode) {e : P.Extension}, e.Certified →
        ∀ (z : P.Sibling m e)
          (w : P.Monitor s Y π z) (x : P.bill.studio.Sightline P.F.cone m Y)
          (p : Joint P π)
          (j) (h : p.live j) {X} (f : X ⟶ P.earned m j)
          {D} (g : D ⟶ _),
          (∀ a : D ⟶ D, a ≫ g = 0 → a = 0) →
          ((∃ i : _ ≅ D, i.hom ≫ g =
              (P.bill.studio.seen P.F.cone m Y p.left).map f ≫
                (x.iso (P.key j) p.left h).hom) ↔
           (∃ i : _ ≅ D, i.hom ≫ g =
              (w.seen p.right).map f ≫ (w.iso j p.right h).hom))

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
