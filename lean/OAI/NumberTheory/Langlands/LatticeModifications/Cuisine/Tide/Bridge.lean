module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Reprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Bight
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# The common movement contract
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type} {x : Lot K I} {y : Lot K J}

def Sound (x : Lot K I) (a : Batch x.M.N) :=
  Holds x a ∧ ∀ᶠ i in x.U.f, (a i).Housed (x.hedge.st.K i).tokens

/-- Completion of direct links in two directions:

* up to footprints and length we can transport all sound batches;
* *any* link, on each of two endpoints, can be coupled with
an arbitrary matrix between them. We only lift up to fractions.

Thus even on direct links we can propagate a match through a tape
**whose own lift was not prescribed**.

`Sound` is a domain on the left side only.
-/
structure Bridge (B : Bight x y) where
  link (a b) : B.Spot a b → Prop
  left : B.L.Scales 1
  right : B.R.Scales 1
  follow : Follow x.hedge.st y.hedge.st B.g
  has {a b i} : Sound x a → B.spots a b i → link a b i
  full {a} : Sound x a → ∃ b i, link a b i
  over {a b i} : Sound x a → link a b i → Holds y b ∧ Reprint y.U B.g a b
  base (t : Buoy I K) : Sound x (t.batch x) →
    ∃ i, B.spots (t.batch x) ((t.reindex B.g).batch y) i
  lift {a b c d i j} :
    Sound x a → Sound x c → link a b i → link c d j →
    ∀ f : Tape x.M a c,
      ∃ (u : Tape y.M b b) (v : Tape y.M b d)
        (e : IsoA (meal y.U y.v.lamp b) (meal y.U y.v.lamp b)),
        mealMap y.U y.v.lamp u = e.hom ∧
        Clinks B.L B.R i j (mealMap x.U x.v.lamp f) (e.inv ≫ₐ mealMap y.U y.v.lamp v)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
