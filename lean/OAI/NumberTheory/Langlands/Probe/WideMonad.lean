module

public import OAI.NumberTheory.Langlands.Probe.Inclusion
public import OAI.NumberTheory.Langlands.Probe.TriSum
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The setup for monadic lifting

Small categories C and D are embedded in big settings C', D'. A functor F
between the small categories extends to a right adjoint R between the big.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

universe u v

open CategoryTheory Limits TriCat

variable {C D : TriCat.{0}} {C' : TriCat.{u}} {D' : TriCat.{v}}

/-- Extend a functor to larger categories, and require monadic properties. -/
structure WideMonad (F : C ⥤ D) (i : C ⥤ C') (j : D ⥤ D')
    (L : D' ⥤ C') (R : C' ⥤ D') : Prop where
  exact : Exact F
  inc : Inclusion i
  inc' : Inclusion j
  left : Exact L
  right : Exact R
  comm (X : C) : Nonempty (j.obj (F.obj X) ≅ R.obj (i.obj X))
  adj : Nonempty (L ⊣ R)
  sums : NatSumOver R
  det (X : C') : IsZero (R.obj X) → IsZero X
  small (X : C') : InIm j (R.obj X) → InIm i X

end OAI.NumberTheory.Langlands.Probe
