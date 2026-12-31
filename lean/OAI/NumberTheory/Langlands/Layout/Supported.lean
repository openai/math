module

public import OAI.NumberTheory.Langlands.LayoutSplit

/-!
# Layouts and families of subobjects

A small, exact interface even for approximate layouts.
Used to pass between Frobenius incidence as encoded by subobjects
and by layouts.

* `L.Supported V`: each element of block `i` has a representative
  (an element that it packs to) in `V i`.
* `L.Represents V`: also conversely, each element of `V i` represents
  some element of block `i`.

Whenever `L` is supported on `V`, and `L'` represents `V`, they
are approximately aligned (at low defect). In particular:
to compare two packing maps one may use just one-sided conditions
on blockwise support, if one knows a representing layout exists.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Layout

variable {C : Ac} [Abel C] {X : C} {ι : Type*}

def Supported (L : Layout X ι) (V : ι → Sb X) : Prop :=
  ∀ i, L.split.block i ≤ L.pack.flip.push (V i)

structure Represents (L : Layout X ι) (V : ι → Sb X) : Prop where
  supported : L.Supported V
  le (i) : V i ≤ L.pack.push (L.split.block i)

end OAI.NumberTheory.Langlands.Layout
