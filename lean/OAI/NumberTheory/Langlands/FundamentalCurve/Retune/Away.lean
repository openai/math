module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.PositionSite
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away

/-! Changing away-ring index. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites

variable {k l : Type} [Field k] [Field l]

variable {R : CommAlgCat.{0} k}

private lemma commutes {S} (f : R ⟶ S) (x : k) :
    f (algebraMap k R x) = algebraMap k S x :=
  f.hom.commutes _

private lemma parallel (P : ∀ S, (R ⟶ S) → Prop)
    {T : Type} [CommRing T] (a b : Algebra k T)
    (f : R ⟶ @CommAlgCat.of k _ T _ a)
    (g : R ⟶ @CommAlgCat.of k _ T _ b)
    (h : ∀ x, f x = g x) :
    P _ f ↔ P _ g := by
  have : a = b := Algebra.algebra_ext _ _ fun x =>
    (commutes f x).symm.trans ((h _).trans (commutes g x))
  subst b
  have : f = g := CommAlgCat.hom_ext (AlgHom.ext h)
  cases this
  exact .rfl

lemma away_iff (e : Retag k l) (P : ∀ S, (e.al R ⟶ S) → Prop) (x : R) :
    P _ (toAway (e.al R) x) ↔ P _ (e.via (toAway R x)) :=
  parallel P _ _ (toAway (e.al R) x) (e.via (toAway R x)) fun _ => rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
