module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.HOneExact
import OAI.NumberTheory.Langlands.Hyper.ExtOne.OneMono

/-!
# First cohomology injectivity via a quotient with no sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Hyper

variable {R : Type} [Field R] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C} {P Q : Cᵒᵖ ⥤ ModuleCat.{1} R}

lemma H1.post_injective [CharZero R] {A : Cᵒᵖ ⥤ ModuleCat.{1} R} (u : A ⟶ P) (v : P ⟶ Q)
    (inj : ∀ X, Function.Injective (appm u X))
    (exact : ∀ X y, appm v X y = 0 ↔ y ∈ Set.range (appm u X))
    (hQ : Presheaf.IsSheaf J Q) (zero : ∀ x : Γₘ Q, x = 0) :
    Function.Injective (post (J := J) u) :=
  ExtOne.post_injective (asHom u) (asHom v) inj exact (asSys_isSheaf hQ)
    (fun _ => asGlobal.symm.injective ((zero _).trans (map_zero _).symm))

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

