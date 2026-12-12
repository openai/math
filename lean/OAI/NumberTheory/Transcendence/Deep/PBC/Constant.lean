module

public import OAI.NumberTheory.Transcendence.Deep.PBC.Spec
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom

/-! Étale proper BC for constant torsion coefficients. -/

public section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry

attribute [local irreducible] CxSh.Arrow.rg

universe u
variable {A : Type u} [AddCommGroup A] {X Y X' Y' : Scheme.{0}}
variable {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y}

lemma Et.coeff_isTorsion (h : IsAddTorsion A) (X : Scheme.{0}) :
    (Et.coeff A X).IsTorsion := by
  refine Cx.IsTorsion.const (fun k x => ?_) (EtSite X)
  obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (h (Cx.single.val x))
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Cx.single.ext hx⟩

lemma Et.compare_pull_iff :
    (EtSite.map j).Compare (Et.coeff A X) ↔ (Et.pull A j).Qiso :=
  Geom.Compare.iff_arrow (CxSh.Arrow.const (EtSite.map j) (.id (Cx.single 0 A)))
    rfl (fun _ _ => Function.bijective_id)

namespace EtProperBaseChange

variable [EtProperBaseChange.{u}] [IsProper f]

theorem bc_const (sq : IsPullback j g f i) (h : IsAddTorsion A) :
    ((CxSh.Arrow.const (EtSite.map j) (.id (Cx.single 0 A))).Rpush _ _ _ (EtSite.cart sq)).Qiso :=
  (bc sq (Et.coeff_isGE A X).boundedBelow (Et.coeff_isTorsion h X)).arrow
    (CxSh.Arrow.const (EtSite.map j) (.id (Cx.single 0 A)))
    rfl (fun _ _ => Function.bijective_id)

theorem qiso (sq : IsPullback j g f i)
    {y : Y} {y' : Y'} (hy : IsStrictCenter y) (hy' : IsStrictCenter y') (he : i y' = y)
    (h : IsAddTorsion A) :
    (Et.pull A j).Qiso :=
  Et.compare_pull_iff.mp
    (compare sq hy hy' he (Et.coeff_isGE A X).boundedBelow (Et.coeff_isTorsion h X))

end EtProperBaseChange
end OAI.NumberTheory.Transcendence
