module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckSections

/-!
# Weight twist for module presheaves on a discrete quotient
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

namespace Deck

universe u
variable {R : Type*} [CommRing R] {G : Type} [Group G] (S : Deck D G)
variable {P Q : S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R}

variable (w : G →* R)

/-- Modify restriction maps by the scalar weight of the tag, leaving objects unchanged. -/
def twist (P : S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R) : S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R where
  obj := P.obj
  map f := ModuleCat.ofHom (w (S.tag f.unop) • (P.map f).hom)
  map_id X := by simp
  map_comp f g := by
    ext x
    simp only [unop_comp, tag_comp, map_mul, P.map_comp]
    change ((_ : R) * (_ : R)) • P.map g (P.map f x) = (_ : R) • P.map g ((_ : R) • P.map f x)
    rw [map_smul, ← mul_smul, mul_comm]

theorem twist_map {X Y : S.quot.Test} (f : X ⟶ Y) (x) :
    (S.twist w P).map f.op x = w (S.tag f) • P.map f.op x := rfl

/-- Twist a morphism. -/
def twistMap (η : P ⟶ Q) : S.twist w P ⟶ S.twist w Q where
  app := η.app
  naturality X Y f := by
    ext x
    change η.app Y ((_ : R) • P.map f x) = (_ : R) • Q.map f (η.app X x)
    have h := ConcreteCategory.congr_hom (η.naturality f) x
    rw [map_smul]
    exact congrArg (w (S.tag f.unop) • ·) h


@[simp] theorem twistMap_app (η : P ⟶ Q) (X) : (S.twistMap w η).app X = η.app X := rfl

/-- The twist disappears upstairs. -/
def upstairsTwist (P : S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R) :
    S.upstairs (S.twist w P) ≅ S.upstairs P :=
  NatIso.ofComponents (fun X => Iso.refl _) (by
    intro X Y f
    ext x
    change w (S.tag (S.incl.map f.unop)) • P.map (S.incl.map f.unop).op x = _
    rw [tag_incl, map_one, one_smul]
    rfl)

/-- Twisted descent isomorphism, by reading downstairs sections upstairs. -/
def twistInvariants (P : S.quot.Testᵒᵖ ⥤ ModuleCat.{u} R) :
    Γₘ (S.twist w P) ≃ₗ[R] fixed (fun g => w g • S.pull (P := P) g) :=
  S.invariantsEquiv _ (Γₘ.mapIso (S.upstairsTwist w P).symm) (by
    intro g x
    ext X
    change w g • P.map (S.shift g X).op (x.app ((S.move g).obj X)) =
      w (S.tag (S.shift g X)) • _
    rw [tag_shift]
    rfl)

theorem twistInvariants_app (x : Γₘ (S.twist w P)) (X) :
    (S.twistInvariants w P x).val.app X = x.app (S.incl.obj X) := rfl

end Deck

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
