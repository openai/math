module

public import OAI.NumberTheory.Langlands.Additive

/-!
# Product label hint

An additional unification hint: as in Additive, but to help even when
`Lab.prod` has been unfolded.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

unif_hint {K : LabelKit} (a b : ALab K) (x y : Lab K) where
  a.lab ≟ x
  b.lab ≟ y
  ⊢ (a.prod b).lab ≟ Lab.mk (x × y) (K.rawProd x.str y.str)

end OAI.NumberTheory.Langlands
