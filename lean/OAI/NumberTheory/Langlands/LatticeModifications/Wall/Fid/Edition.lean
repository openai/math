module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Cadastre
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleLaw

/-!
# Intrinsic normalization by re-framing
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Shape

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R}

/-- The point of the raw orbit arising when we edit frames of a
fully marked point.

This uses *actual full* frame changes: by definition a family of
marked chains with frames changed. The parameters (`loft`) are
Teichmüller digits of these changes.

We use this map at the origin as calibration. The criterion
is: there's a bivariant class on this map

* pulling the proposed cycle to the digit parameter orientation,
* of local degree one.

Thus it's really a single edition, not e.g. the sum over all
branches over a given orbit point. -/
def edition (S : Shape R) : Cadastre S := fun {l X} f b c =>
  ∀ [NeZero l],
  ∃ (_ : Good X) (g : S.loft l ⟶ X),
    (∀ (A : R.Alg) (v : S.loft l A),
      f.app (g.app v) =
        ((b.map (fromBase A)).act _ (wing_fits ⊤ v)).low l) ∧
    IsolatedAt g (S.loftOrigin l) ∧
    ∃ α : Op g,
      α.eval (ECy.eval (𝟙 X) c) = (S.loftOp l).eval (ptClass _) ∧
      α.localDegree (S.loftOrigin l) = 1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
