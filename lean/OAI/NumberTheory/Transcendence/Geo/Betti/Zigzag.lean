module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Germ
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramRG

/-!
# The singular–Godement comparison zigzag

```
              toMiddle       constToMiddle
    cochains -------> middle <------- sheafTheory
```

Here `sheafTheory` computes cohomology of the constant sheaf,
and `middle` hypercohomology of the sheafified singular cochains.

We define this first with test cochains, naturally in `Test` (and
the coefficient group), then specialize to singular cochains.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Betti

open Cx (NatX)

namespace Test

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {X Y : Test}

abbrev cochains (A : Type) [AddCommGroup A] : Testᵒᵖ ⥤ Cx where
  obj X := X.unop.cochain A
  map f := pull A f.unop
  map_id _ := pull_id
  map_comp _ _ := pull_comp _ _

abbrev middle (A : Type) [AddCommGroup A] := (coeffs A).Rsections

abbrev sheafTheory (A : Type) [AddCommGroup A] := (constants A).Rsections


def globalNat (A : Type) [AddCommGroup A] :
    NatX (cochains A) (coeffs A).globalCx where
  app X := X.unop.toGlobal A
  naturality f := Cx.Hom.ext fun _ c => CxSh.section_ext fun x _ =>
    stalkMap_germ_apply f.unop x c

def toMiddle (A : Type) [AddCommGroup A] :
    NatX (cochains A) (middle A) :=
  (coeffs A).intoRsections.comp (globalNat A)

def constToMiddle (A : Type) [AddCommGroup A] :
    NatX (sheafTheory A) (middle A) :=
  (coeffsAug A).rg

theorem toMiddle_app (X : Testᵒᵖ) :
    (toMiddle A).app X = (X.unop.sheaf A).intoRsections.comp (X.unop.toGlobal A) := rfl

theorem constToMiddle_app (X : Testᵒᵖ) :
    (constToMiddle A).app X = (X.unop.sheafAug A).rg := rfl

def postNat (u : A →+ B) : NatX (cochains A) (cochains B) where
  app X := SS.post X.unop.K u
  naturality _ := rfl

def middlePost (u : A →+ B) : NatX (middle A) (middle B) :=
  (coeffsPost u).rg

def theoryPost (u : A →+ B) : NatX (sheafTheory A) (sheafTheory B) :=
  (Coeffs.Hom.const sites (Cx.single.map 0 u)).rg

theorem middlePost_constToMiddle (u : A →+ B) :
    (middlePost u).comp (constToMiddle A) = (constToMiddle B).comp (theoryPost u) := by
  unfold middlePost constToMiddle theoryPost
  rw [← Coeffs.Hom.rg_comp, ← Coeffs.Hom.rg_comp, coeffsPost_aug]

theorem middlePost_toMiddle (u : A →+ B) :
    (middlePost u).comp (toMiddle A) = (toMiddle B).comp (postNat u) := by
  unfold middlePost toMiddle
  rw [← Cx.NatX.comp_assoc, ← (coeffsPost u).intoRsections]
  rfl

end Test

def coeffSection (S : Site) (K : Cx) : K ⟶ₖ (CxSh.const S K).globalCx :=
  CxSh.toSection _ _ (fun _ _ => .id _) (fun _ x _ _ _ => Sheets.global_const S x _)

def coeffUnit (S : Site) (K : Cx) : K ⟶ₖ (CxSh.const S K).Rsections :=
  (CxSh.const S K).intoRsections.comp (coeffSection S K)

theorem coeffUnit_nat {S : Site} {T : Site} (f : Geom S T)
    {K : Cx} {L : Cx} (m : K ⟶ₖ L) :
    (CxSh.Arrow.const f m).rg.comp (coeffUnit T K) = (coeffUnit S L).comp m := by
  unfold coeffUnit
  rw [← Cx.Hom.comp_assoc, ← (CxSh.Arrow.const f m).intoRsections]
  rfl

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

namespace Test

theorem toMiddle_aug (X : Testᵒᵖ) :
    ((toMiddle A).app X).comp (SS.augMap A X.unop.K) =
      ((constToMiddle A).app X).comp (coeffUnit (TopSite X.unop) (Cx.single 0 A)) := by
  rw [toMiddle_app, constToMiddle_app, coeffUnit, ← Cx.Hom.comp_assoc (X.unop.sheafAug A).rg,
    ← CxSh.Hom.intoRsections]
  rfl

end Test

abbrev constantCoeffs (A : Type) [AddCommGroup A] : Coeffs topSites :=
  Coeffs.const topSites (Cx.single 0 A)

/-- Godement presheaf of complexes on topological spaces. -/
abbrev sheafTheory (A : Type) [AddCommGroup A] :=
  (constantCoeffs A).Rsections

abbrev middle (A : Type) [AddCommGroup A] :=
  Test.singular.op ⋙ Test.middle A

def toMiddle (A : Type) [AddCommGroup A] :
    NatX (cochains A) (middle A) :=
  (Test.toMiddle A).whisker Test.singular.op

def constToMiddle (A : Type) [AddCommGroup A] :
    NatX (sheafTheory A) (middle A) :=
  (Test.constToMiddle A).whisker Test.singular.op

theorem toMiddle_app (X : TopCat.{0}ᵒᵖ) :
    (toMiddle A).app X = (Test.toMiddle A).app (Test.singular.op.obj X) := rfl

theorem constToMiddle_app (X : TopCat.{0}ᵒᵖ) :
    (constToMiddle A).app X = (Test.constToMiddle A).app (Test.singular.op.obj X) := rfl

def middlePost (u : A →+ B) : NatX (middle A) (middle B) :=
  (Test.middlePost u).whisker Test.singular.op

def theoryPost (u : A →+ B) : NatX (sheafTheory A) (sheafTheory B) :=
  (Coeffs.Hom.const topSites (Cx.single.map 0 u)).rg

theorem middlePost_constToMiddle (u : A →+ B) :
    (middlePost u).comp (constToMiddle A) = (constToMiddle B).comp (theoryPost u) :=
  congrArg (fun z => z.whisker Test.singular.op) (Test.middlePost_constToMiddle u)

theorem middlePost_toMiddle (u : A →+ B) :
    (middlePost u).comp (toMiddle A) =
      (toMiddle B).comp (.ofNatTrans (postNat u)) :=
  congrArg (fun z => z.whisker Test.singular.op) (Test.middlePost_toMiddle u)

theorem toMiddle_aug (X : TopCat.{0}ᵒᵖ) :
    ((toMiddle A).app X).comp (SS.augMap A (sing X.unop)) =
      ((constToMiddle A).app X).comp (coeffUnit (TopSite X.unop) (Cx.single 0 A)) :=
  Test.toMiddle_aug (Test.singular.op.obj X)

end OAI.NumberTheory.Transcendence.Betti
