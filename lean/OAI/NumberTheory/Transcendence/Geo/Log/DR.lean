module

public import OAI.NumberTheory.Transcendence.Geo.Log.Family
public import OAI.NumberTheory.Transcendence.Geo.Log.Space

/-!
# Relative logarithmic de Rham complexes

* `LogFam.spaces` lifts diagrams of log families to `DiffSpace`.
* `LogFam.DR` the resulting presheaf of relative de Rham cochains.
* `LogFam.DMap.dr` maps across varying base.
* `LogFam.drScalar` action of scalar constants given on the base.

Performance: keeps strict reindexing. When only using abstract functoriality
and not looking inside, consider:

    open OAI.NumberTheory.Transcendence
    attribute [local irreducible]
      DiffSpace.derived LogFam.space LogFam.Map.space LogFam.spaceScalar

When crossing into the Godement definitions, `DR_eq`, `DMap.dr_eq`,
`drScalar_eq` identify this API definitionally, also
`of_Rsections`, `DMap.of_rg`. In that setting consider omitting the
above attributes and setting instead:

    attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg

(As usual, local irreducibility can lead to invalid-projection or type
mismatch errors when reducing another definition that looks inside.
Adjust the list as appropriate.)
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.LogFam

variable {J I : Type*} [Category* J] [Category* I]
variable {S T U : LogSch}
variable {A : LogFam S} {B : LogFam T} {C : LogFam U}
variable {u : S ⟶ T} {v : T ⟶ U}
variable {X : J ⥤ LogFam S} {Y : J ⥤ LogFam T} {Z : J ⥤ LogFam U}

@[implicit_reducible]
def space (A : LogFam S) : DiffSpace :=
  ⟨_, A.total.PL, A.diff⟩

namespace Map

def space (f : A.Map B u) : A.space ⟶ B.space :=
  ⟨f.hom.pl.arrow, f.allows⟩

lemma space_congr {f : A.Map B u} {u' : S ⟶ T} {g : A.Map B u'}
    (e : f.hom = g.hom) : f.space = g.space :=
  DiffSpace.hom_ext (congrArg (fun a => a.pl.arrow) e)

lemma space_id : space (𝟙 A) = 𝟙 _ :=
  DiffSpace.hom_ext (LogSch.id_pl _)

lemma space_comp (f : A.Map B u) (g : B.Map C v) :
    (g.comp f).space = f.space ≫ g.space :=
  DiffSpace.hom_ext (LogSch.comp_pl ..)

end Map

variable {R L : Type} [CommRing R] [CommRing L]
variable {α : R →+* T.X.𝒪.Sections} {β : L →+* S.X.𝒪.Sections}

def spaceScalar (A : LogFam S) (β : L →+* S.X.𝒪.Sections) : A.space.Scalar L :=
  ⟨A.scalarSection β, DiffSh.rel_over _ β⟩

lemma Map.spaceScalar_maps (f : A.Map B u) (σ : R →+* L)
    (h : ∀ r, u.mapSec (α r) = β (σ r)) :
    (B.spaceScalar α).Maps (A.spaceScalar β) σ f.space :=
  fun r => (f.mapSec (α r)).trans (congrArg _ (h r))

section

attribute [local irreducible] space Map.space spaceScalar

@[implicit_reducible]
def spaces (X : J ⥤ LogFam S) : J ⥤ DiffSpace where
  obj i := (X.obj i).space
  map f := (X.map f).space
  map_id i := by rw [X.map_id]; exact Map.space_id
  map_comp f g := by
    rw [X.map_comp]
    exact (Map.space_congr rfl).trans (Map.space_comp (X.map f) (X.map g))

def DMap.spacesMap (f : DMap X Y u) : spaces X ⟶ spaces Y where
  app i := (f.app i).space
  naturality _ _ g :=
    (Map.space_comp _ _).symm.trans
      ((Map.space_congr (f.naturality g)).trans (Map.space_comp _ _))

def spaceScalars (X : J ⥤ LogFam S) (β : L →+* S.X.𝒪.Sections) :
    DiffSpace.Scalars (spaces X) L where
  app i := (X.obj i).spaceScalar β
  natural f := (X.map f).spaceScalar_maps _ (fun _ => by rw [LogSch.id_mapSec]; rfl)

namespace DMap

lemma spacesMap_congr {f : DMap X Y u} {u' : S ⟶ T} {g : DMap X Y u'}
    (h : ∀ i, (f.app i).hom = (g.app i).hom) :
    f.spacesMap = g.spacesMap :=
  NatTrans.ext (funext fun i => Map.space_congr (h i))

@[simp] lemma spacesMap_id : (ofHom (𝟙 X)).spacesMap = 𝟙 _ :=
  NatTrans.ext (funext fun _ => Map.space_id)

lemma spacesMap_comp (f : DMap X Y u) (g : DMap Y Z v) :
    (g.comp f).spacesMap = f.spacesMap ≫ g.spacesMap :=
  NatTrans.ext (funext fun i => Map.space_comp (f.app i) (g.app i))

lemma spacesMap_whisker (f : DMap X Y u) (G : I ⥤ J) :
    (f.whisker G).spacesMap = Functor.whiskerLeft G f.spacesMap := rfl

lemma spaceScalars_maps (f : DMap X Y u) (σ : R →+* L)
    (h : ∀ r, u.mapSec (α r) = β (σ r)) :
    (spaceScalars Y α).Maps (spaceScalars X β) σ f.spacesMap :=
  fun i => (f.app i).spaceScalar_maps σ h

end DMap

attribute [local irreducible] DiffSpace.derived

/-- Relative log de Rham cochains on each log family in a diagram. -/
@[implicit_reducible]
def DR (X : J ⥤ LogFam S) : Jᵒᵖ ⥤ Cx :=
  DiffSpace.derived.eval (spaces X)

/-- The scalar action. -/
@[implicit_reducible]
def drScalar (X : J ⥤ LogFam S) (β : L →+* S.X.𝒪.Sections) :
    Cx.ScalarF L (DR X) :=
  DiffSpace.derived.scalars (spaceScalars X β)

lemma DR_pre (X : J ⥤ LogFam S) (G : I ⥤ J) :
    DR (G ⋙ X) = G.op ⋙ DR X := rfl

namespace DMap

def dr (f : DMap X Y u) : Cx.NatX (DR Y) (DR X) :=
  DiffSpace.derived.nat f.spacesMap

lemma dr_congr {f : DMap X Y u} {u' : S ⟶ T} {g : DMap X Y u'}
    (h : ∀ i, (f.app i).hom = (g.app i).hom) :
    f.dr = g.dr :=
  congrArg DiffSpace.derived.nat (spacesMap_congr h)

@[simp] lemma dr_castBase (f : DMap X Y u) {u' : S ⟶ T} (e : u = u') :
    (f.castBase e).dr = f.dr := dr_congr fun _ => rfl

@[simp] lemma dr_id : (ofHom (𝟙 X)).dr = .id _ := by
  rw [dr, spacesMap_id]
  exact DiffSpace.derived.nat_id

lemma dr_comp (f : DMap X Y u) (g : DMap Y Z v) :
    (g.comp f).dr = f.dr.comp g.dr := by
  rw [dr, spacesMap_comp]
  exact DiffSpace.derived.nat_comp ..

lemma dr_whisker (f : DMap X Y u) (G : I ⥤ J) :
    (f.whisker G).dr = f.dr.whisker G.op := rfl

lemma dr_whiskerRight (X : J ⥤ LogFam S) {G H : I ⥤ J} (θ : G ⟶ H) :
    (ofHom (Functor.whiskerRight θ X)).dr =
      .ofNatTrans (Functor.whiskerRight (NatTrans.op θ) (DR X)) := rfl

lemma dr_semi (f : DMap X Y u) (σ : R →+* L)
    (h : ∀ r, u.mapSec (α r) = β (σ r)) :
    letI := drScalar Y α
    letI := drScalar X β
    f.dr.Semilinear σ :=
  DiffSpace.derived.semi_nat (f.spaceScalars_maps σ h)

lemma dr_linear {X' : J ⥤ LogFam S} (f : DMap X X' (𝟙 S)) (β : L →+* S.X.𝒪.Sections) :
    letI := drScalar X' β
    letI := drScalar X β
    f.dr.Linear L :=
  f.dr_semi (α := β) (β := β) (RingHom.id L) (fun _ => by rw [LogSch.id_mapSec]; rfl)

end DMap
end

/-! ### Identifications -/

lemma spaces_eq (X : J ⥤ LogFam S) : spaces X = (diffs X).spaces := rfl

lemma spaces_diffs (X : J ⥤ LogFam S) : DiffSpace.diffs (spaces X) = diffs X := rfl

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg

lemma DR_eq (X : J ⥤ LogFam S) :
    DR X = (coeffs X).Rsections := rfl

lemma DMap.dr_eq (f : DMap X Y u) :
    f.dr = f.coeffArrow.rg := rfl

lemma drScalar_eq (X : J ⥤ LogFam S) (β : L →+* S.X.𝒪.Sections) :
    letI : (coeffs X).Scalar L := (constMap X β).scalar
    drScalar X β = (inferInstance : Cx.ScalarF L (coeffs X).Rsections) := rfl

/-- Transfer a goal from the expanded Godement cochain definition.
Useful if matching the two by unification directly at a use site
is too expensive. -/
lemma of_Rsections (X : J ⥤ LogFam S) (β : L →+* S.X.𝒪.Sections)
    (P : ∀ F : Jᵒᵖ ⥤ Cx.{0}, [Cx.ScalarF L F] → Prop)
    (h : letI : (coeffs X).Scalar L := (constMap X β).scalar
         P (coeffs X).Rsections) :
    letI := drScalar X β
    P (DR X) := h

lemma DMap.of_rg (f : DMap X Y u) (α : R →+* T.X.𝒪.Sections) (β : L →+* S.X.𝒪.Sections)
    (P : ∀ (G F : Jᵒᵖ ⥤ Cx.{0}), [Cx.ScalarF R G] → [Cx.ScalarF L F] → Cx.NatX G F → Prop)
    (h : letI : (coeffs Y).Scalar R := (constMap Y α).scalar
         letI : (coeffs X).Scalar L := (constMap X β).scalar
         P (coeffs Y).Rsections (coeffs X).Rsections f.coeffArrow.rg) :
    letI := drScalar Y α
    letI := drScalar X β
    P (DR Y) (DR X) f.dr := h

end OAI.NumberTheory.Transcendence.LogFam
