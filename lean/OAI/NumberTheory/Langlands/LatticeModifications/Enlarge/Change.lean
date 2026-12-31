module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mint.Tails
public import OAI.NumberTheory.Langlands.DG.DGPlay

/-!
# Change of mint

For the comparison with enlarged coefficients we may have to change
the mint even before passing to the larger coefficient system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open _root_.CategoryTheory DG
open scoped Ac

/-- Compare two realizations of the same abelian coefficients,
compatibly with zeroth cohomology. -/
structure Change {H : Heart} {Y : Mint H} (y : Y.Tails) (Z : Mint H) where
  f : Y.metal.C ⟶ Z.metal.C
  shows : f.Shows Y.metal.price Z.metal.price 1
  a : Y.up ⋙ f.h ≅ Z.up
  h : AI (Y.H0.seq Z.lift) ((acFunctor f.h).seq (Z.metal.price.coh (-1/2)))
  settle (X) :
    (h.app (Y.rise X)).hom ≫ₐ
      (Z.metal.price.coh (-1/2)).map (acIso (a.app X)).hom ≫ₐ
      ((Z.metal.price.heartCoh (-1/2)).app (Z.lift X)).inv =
    Z.lift.map (y.settle.app X).hom

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
