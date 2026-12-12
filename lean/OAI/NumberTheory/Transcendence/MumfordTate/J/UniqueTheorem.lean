module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniqueTensor
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys


@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Deep

/-- The maximal Hodge cover above a geometric system is
characterized up to unique iso by the image of the
adelic representation (up to commensurability).
Maximal Hodge covers are functorial for compatible surjections,
in particular under restriction to a tensor subcategory. -/
structure Uniqueness : Prop where
  intrinsic : IntrinsicAll (Geometric comparisonPP)
  functorial : Functorial
  tensor_input : TensorFunctorialityInput

end OAI.NumberTheory.Transcendence.MumfordTate.J
