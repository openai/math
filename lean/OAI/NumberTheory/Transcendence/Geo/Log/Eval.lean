module

public import OAI.NumberTheory.Transcendence.Geo.Log.DR
public import OAI.NumberTheory.Transcendence.Geo.Log.FormDegree

/-!
# Functorial theories on log families

`evalObj` and `Map.eval` on single families.
`eval` and `DMap.eval` on diagrams, strictly compatible with reindexing.

`eval derived` is `DR`; `eval (derivedF p)` is `DRF`.
For performance see also `DR` and `FormDegree`.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.LogFam

open DiffSpace

variable {S T U : LogSch}
variable {A : LogFam S} {B : LogFam T} {C : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}
variable {J I : Type*} [Category* J] [Category* I]
variable {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {Z : J ⥤ LogFam U}
variable {K L : Type} [CommRing K] [CommRing L]
variable {α : K →+* T.X.𝒪.Sections} {β : L →+* S.X.𝒪.Sections}

section

attribute [local irreducible]
  derived derivedF incF
  space Map.space spaceScalar

variable (F : Theory)

abbrev evalObj (A : LogFam S) := F.obj A.space

abbrev evalAction (A : LogFam S) (β : L →+* S.X.𝒪.Sections) : (A.evalObj F).Scalar L :=
  F.scalar (A.spaceScalar β)

def Map.eval (f : A.Map B u) : B.evalObj F ⟶ₖ A.evalObj F :=
  F.map f.space

lemma Map.eval_id (A : LogFam S) : Map.eval F (𝟙 A) = .id _ := by
  rw [Map.eval, Map.space_id, F.map_id]

lemma Map.eval_comp (f : A.Map B u) (g : B.Map C v) :
    (g.comp f).eval F = (f.eval F).comp (g.eval F) := by
  rw [Map.eval, Map.space_comp, F.map_comp]; rfl

lemma Map.eval_congr {u' : S ⟶ T} {f : A.Map B u} {g : A.Map B u'} (h : f.hom = g.hom) :
    f.eval F = g.eval F := congrArg F.map (Map.space_congr h)

lemma Map.eval_semi (f : A.Map B u) (σ : K →+* L) (h : ∀ r, u.mapSec (α r) = β (σ r)) :
    letI := B.evalAction F α
    letI := A.evalAction F β
    (f.eval F).Semilinear σ :=
  F.semi (f.spaceScalar_maps σ h)

@[implicit_reducible]
def eval (X : J ⥤ LogFam S) : Jᵒᵖ ⥤ Cx :=
  F.eval (spaces X)

@[implicit_reducible]
def evalScalar (X : J ⥤ LogFam S) (β : L →+* S.X.𝒪.Sections) : Cx.ScalarF L (eval F X) :=
  F.scalars (spaceScalars X β)

lemma eval_pre (X : J ⥤ LogFam S) (G : I ⥤ J) :
    eval F (G ⋙ X) = G.op ⋙ eval F X := rfl

namespace DMap

def eval (f : DMap X Y u) : Cx.NatX (LogFam.eval F Y) (LogFam.eval F X) :=
  F.nat f.spacesMap

lemma eval_app (f : DMap X Y u) (j : Jᵒᵖ) : (f.eval F).app j = (f.app j.unop).eval F := rfl

@[simp] lemma eval_id : (ofHom (𝟙 X)).eval F = .id _ := by
  rw [eval, spacesMap_id]; exact F.nat_id

lemma eval_comp (f : DMap X Y u) (g : DMap Y Z v) :
    (g.comp f).eval F = (f.eval F).comp (g.eval F) := by
  rw [eval, spacesMap_comp]; exact F.nat_comp ..

lemma eval_congr {u' : S ⟶ T} {f : DMap X Y u} {g : DMap X Y u'}
    (h : ∀ i, (f.app i).hom = (g.app i).hom) : f.eval F = g.eval F :=
  congrArg F.nat (spacesMap_congr h)

@[simp] lemma eval_castBase (f : DMap X Y u) {u' : S ⟶ T} (e : u = u') :
    (f.castBase e).eval F = f.eval F := eval_congr F fun _ => rfl

lemma eval_whisker (f : DMap X Y u) (G : I ⥤ J) :
    (f.whisker G).eval F = (f.eval F).whisker G.op := rfl

lemma eval_whiskerRight (X : J ⥤ LogFam S) {G H : I ⥤ J} (θ : G ⟶ H) :
    (ofHom (Functor.whiskerRight θ X)).eval F =
      .ofNatTrans (Functor.whiskerRight (NatTrans.op θ) (LogFam.eval F X)) := rfl

lemma eval_semi (f : DMap X Y u) (σ : K →+* L) (h : ∀ r, u.mapSec (α r) = β (σ r)) :
    letI := evalScalar F Y α
    letI := evalScalar F X β
    (f.eval F).Semilinear σ :=
  F.semi_nat (f.spaceScalars_maps σ h)

lemma eval_linear {X' : J ⥤ LogFam S} (f : DMap X X' (𝟙 S)) (β : L →+* S.X.𝒪.Sections) :
    letI := evalScalar F X' β
    letI := evalScalar F X β
    (f.eval F).Linear L :=
  f.eval_semi F (α := β) (β := β) (RingHom.id L) (fun _ => by rw [LogSch.id_mapSec]; rfl)

end DMap

variable {F G : Theory}

def evalMap (w : TheoryMap F G) (X : J ⥤ LogFam S) : Cx.NatX (eval F X) (eval G X) :=
  w.eval (spaces X)

lemma evalMap_linear (w : TheoryMap F G) (X : J ⥤ LogFam S) (β : L →+* S.X.𝒪.Sections) :
    letI := evalScalar F X β
    letI := evalScalar G X β
    (evalMap w X).Linear L :=
  w.eval_linear (spaceScalars X β)

lemma DMap.eval_nat (f : DMap X Y u) (w : TheoryMap F G) :
    (f.eval G).comp (evalMap w Y) = (evalMap w X).comp (f.eval F) :=
  w.eval_nat f.spacesMap

/-! ## Particular theories -/

lemma eval_derived (X : J ⥤ LogFam S) : eval derived X = DR X := rfl

lemma evalScalar_derived (X : J ⥤ LogFam S) (β : L →+* S.X.𝒪.Sections) :
    evalScalar derived X β = drScalar X β := rfl

lemma DMap.eval_derived (f : DMap X Y u) : f.eval derived = f.dr := rfl

abbrev DRF (X : J ⥤ LogFam S) (p : ℤ) := eval (derivedF p) X

abbrev DMap.drF (f : DMap X Y u) (p : ℤ) := f.eval (derivedF p)

abbrev drInc (X : J ⥤ LogFam S) (p : ℤ) : Cx.NatX (DRF X p) (DR X) :=
  evalMap (incF p) X

end

-- Design identification (rfl; crossing directly can be expensive):
-- DRF X p = ((coeffs X).cut p).cx.Rsections
-- drInc X p = ((coeffs X).cut p).ι.rg
-- f.drF p = (f.coeffArrow.restrict (Coeffs.cut.mapsTo _ p)).rg

end OAI.NumberTheory.Transcendence.LogFam
