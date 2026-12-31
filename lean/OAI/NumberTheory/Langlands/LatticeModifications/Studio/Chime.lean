module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Waltz
public import OAI.NumberTheory.Langlands.LatticeModifications.Correct

/-!
# Statement: Waltzes of seed realizations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Studio

open DG Torsion _root_.CategoryTheory

variable {ι : Type} {U : Studio ι}

/-- The torsion property (inferring Slits in the section from the drum condition
at all live packets) applies:

* on the seal of the studio as-is;
* on every tester display;
* on every seal expanding a display by putting further display arrows in the
  seed set.

The last is highly generic: take any representation g on a triangulated category
with a showing map to the display.

Through a single lab in Valid (e.g. narrow paid footing); thus also when sealing
directly through every display price of the full cone.
-/
structure Chime (U : Studio ι) (L : Lab ι) : Prop where
  stage (m) : U.Waltzes ((U.stage L).gen m)
  display {Y : Mint U.heart} {r} : Y.Good r → U.Waltzes (U.shadow Y)
  via {Y : Mint U.heart} {r} (_ : Y.Good r)
    {C : DGCat.{0}} [Stable C] {g : U.seed.Rep C.Obj}
    (p : (ι → ℂ) → Price C.triCat) (F : C ⟶ U.test.Rep Y.metal.C)
    {a} {feasible : U.test.Feasible Y.metal.C} :
    (∀ ⦃z⦄, z ∈ L.tube →
      F.Shows (p z) ((U.test.venue Y.metal.price feasible).P.price z) a) →
    Nonempty (g.post F.h ≅ U.shadow Y) → U.Waltzes g

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications
