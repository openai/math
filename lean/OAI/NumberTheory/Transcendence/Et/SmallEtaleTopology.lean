module

public import OAI.NumberTheory.Transcendence.Deep.Et.Map
public import OAI.NumberTheory.Transcendence.ToposInterop.Charts
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The Mathlib small étale topology

To identify our model with Mathlib, we rechart it, using Mathlib's category
`X.Etale` rather than `X.EtChart` as the category of charts.
The chart categories are strictly isomorphic and we get inverse geometric
equivalences. The topology then agrees with `smallEtaleTopology X` by
equality. This lets us use all the topos comparison results without an
intervening change-of-charts functor on the Mathlib side.

Also: the geometric morphism associated to a scheme morphism models the
usual base-change functor on these charts, giving the identification of
pullback and pushforward functors on sheaves. (We work with values in
`Type 1`, as needed for applications to cohomology; the site/point
identifications themselves don't involve a coefficient universe.)
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.EtID

open AlgebraicGeometry CategoryTheory
open scoped OAI.NumberTheory.Transcendence.ToposInterop

variable (X : Scheme.{0})

@[implicit_reducible]
def exportChart : X.EtChart ⥤ X.Etale := OverChart.toOver _ _

@[implicit_reducible]
def importChart : X.Etale ⥤ X.EtChart := OverChart.ofOver _ _

lemma export_import_chart : importChart X ⋙ exportChart X = 𝟭 _ := rfl

lemma import_export_chart : exportChart X ⋙ importChart X = 𝟭 _ := rfl

abbrev site : Site where
  Obj := X.Etale
  pt := X.GeomPt
  ptOver U := (EtSite X).ptOver ((importChart X).obj U)
  map i := (EtSite X).map ((importChart X).map i)
  map_id p x := (EtSite X).map_id p x
  map_comp i j := (EtSite X).map_comp ((importChart X).map i) ((importChart X).map j)
  inhabited p := by
    obtain ⟨U,h⟩ := (EtSite X).inhabited p
    exact ⟨(exportChart X).obj U,h⟩
  refine_pair x y := by
    obtain ⟨U,z,i,j,hi,hj⟩ := (EtSite X).refine_pair x y
    exact ⟨(exportChart X).obj U, z, (exportChart X).map i, (exportChart X).map j, hi, hj⟩
  refine_eq i j p x e := by
    obtain ⟨U,z,k,hk,w⟩ := (EtSite X).refine_eq _ _ x e
    exact ⟨(exportChart X).obj U, z, (exportChart X).map k, hk,
      congrArg ((exportChart X).map) w⟩

/-- Inverse image goes native → Mathlib. -/
@[implicit_reducible]
def send : Geom (site X) (EtSite X) where
  pt p := p
  over U := (site X).chart ((exportChart X).obj U)
  map i := ((site X).chart_good ((exportChart X).map i)).map

@[implicit_reducible]
def recv : Geom (EtSite X) (site X) where
  pt p := p
  over U := (EtSite X).chart ((importChart X).obj U)
  map i := ((EtSite X).chart_good ((importChart X).map i)).map

lemma send_recv : (send X).comp (recv X) = .id _ := by
  refine Geom.ext (fun _ => rfl) fun U => ?_
  change ((recv X).pullSheets ((site X).chart ((exportChart X).obj U))).Map _ (fun _ a => a)
  rw [Geom.pull_chart]
  exact Sheets.Map.id _

lemma recv_send : (recv X).comp (send X) = .id _ := by
  refine Geom.ext (fun _ => rfl) fun U => ?_
  change ((send X).pullSheets ((EtSite X).chart ((importChart X).obj U))).Map _ (fun _ a => a)
  rw [Geom.pull_chart]
  exact Sheets.Map.id _

variable {X}

abbrev point (p : X.GeomPt) := Scheme.pointSmallEtale p.hom

/-- Witness that our points are the standard geometric points.
Compare `Site.fiberUp`, `Site.toPoint`: same functor, up to the
following equivalence and a `ULift` there to work in larger universes. -/
def pointEquiv (p : X.GeomPt) (U : X.Etale) :
    (site X).ptOver U p ≃ (point p).fiber.obj U where
  toFun t := Over.homMk t.hom t.fac
  invFun t := ⟨t.left, Over.w t⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma pointEquiv_natural (p : X.GeomPt) {U V : X.Etale} (i : U ⟶ V) (x) :
    pointEquiv p V ((site X).map i p x) = (point p).fiber.map i (pointEquiv p U x) := rfl

variable (X)

lemma topology_eq : (site X).topology = X.smallEtaleTopology := by
  ext U R
  rw [Site.mem_topology_iff]
  constructor
  · intro h
    obtain ⟨I,V,i,rfl⟩ := R.exists_eq_ofArrows
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    apply Set.eq_univ_iff_forall.mpr
    intro a
    obtain ⟨p,rfl⟩ := OverPoint.center_surjective a
    obtain ⟨W,t,j,e,_,_,_,⟨k⟩,rfl⟩ := h (p.push U.hom) (p.taut U.hom)
    exact Set.mem_iUnion.mpr ⟨k, ⟨_, congrArg
      (fun t : (site X).ptOver U _ => t.up.center) e⟩⟩
  · intro h p x
    obtain ⟨V,i,hi,y,e⟩ := (point p).jointly_surjective R h (pointEquiv p U x)
    exact ⟨V,(pointEquiv p V).symm y,i, (pointEquiv p U).injective e, hi⟩

/-- The topos equivalence, for our recharted site. -/
abbrev shEquiv : Sh.{_,1} (site X) ≌ Sheaf X.smallEtaleTopology (Type 1) :=
  Site.shEquivSheaf.{1,0} (site X) (topology_eq X)

abbrev abEquiv : AbSh.{_,1} (site X) ≌ Sheaf X.smallEtaleTopology AddCommGrpCat.{1} :=
  Site.abEquivSheaf.{1,0} (site X) (topology_eq X)

variable {X} {Y : Scheme.{0}} (f : X ⟶ Y)

def baseChange : Y.Etale ⥤ X.Etale :=
  letI : MorphismProperty.HasPullbacksAlong (@Etale.{0}) f := ⟨fun _ _ => inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong (@Etale.{0}) f :=
    ⟨fun sq h => MorphismProperty.IsStableUnderBaseChange.of_isPullback sq h⟩
  MorphismProperty.Over.pullback (@Etale.{0}) ⊤ f

@[implicit_reducible]
def map : Geom (site X) (site Y) :=
  ((recv Y).comp (EtSite.map f)).comp (send X)

lemma send_map : (send Y).comp (map f) = (EtSite.map f).comp (send X) := by
  rw [map, ← Geom.comp_assoc, ← Geom.comp_assoc, send_recv, Geom.id_comp]

lemma over_map (U : Y.Etale) :
    (map f).over U = (send X).pullSheets ((EtSite.map f).over ((importChart Y).obj U)) :=
  congrArg (send X).pullSheets ((EtSite.map f).pull_chart _)

open CategoryTheory.Limits

lemma baseChange_fst {U V : Y.Etale} (i : U ⟶ V) :
    ((baseChange f).map i).left ≫ pullback.fst V.hom f = pullback.fst U.hom f ≫ i.left :=
  pullback.lift_fst ..

def models : (map f).Models (baseChange f) where
  sec U := ((map f).over U).mkSec
    (fun _ t => t.map (IsPullback.of_hasPullback U.hom f).toCommSq)
    (by
      rw [over_map]
      exact (send X).pull_good ((site X).chart_good_id _)
        (OverSite.square_good (V := (importChart Y).obj U)
          (((importChart Y).obj U).isPullback f).toCommSq))
  bijective U _ := OverPoint.Lift.map_bijective (IsPullback.of_hasPullback U.hom f)
  natural {U V} i p x := OverPoint.Lift.ext (by
    show (x.hom ≫ pullback.fst U.hom f) ≫ i.left =
      (x.hom ≫ ((baseChange f).map i).left) ≫ pullback.fst V.hom f
    calc
      (x.hom ≫ pullback.fst U.hom f) ≫ i.left =
          x.hom ≫ (pullback.fst U.hom f ≫ i.left) := Category.assoc ..
      _ = x.hom ≫ (((baseChange f).map i).left ≫ pullback.fst V.hom f) :=
        congrArg (x.hom ≫ ·) (baseChange_fst f i).symm
      _ = (x.hom ≫ ((baseChange f).map i).left) ≫ pullback.fst V.hom f :=
        (Category.assoc ..).symm)

instance : (baseChange f).IsContinuous Y.smallEtaleTopology X.smallEtaleTopology :=
  (models f).isContinuous (topology_eq X) (topology_eq Y)

abbrev pushAb :=
  (baseChange f).sheafPushforwardContinuous AddCommGrpCat.{1}
    Y.smallEtaleTopology X.smallEtaleTopology

instance : (pushAb f).IsRightAdjoint :=
  Geom.Models.rightAdjointAb.{1,1,0} (models f) (topology_eq X) (topology_eq Y)

abbrev pullAb :=
  (baseChange f).sheafPullback AddCommGrpCat.{1} Y.smallEtaleTopology X.smallEtaleTopology

abbrev pushAbIso :
    (map f).pushAbFunctor ⋙ (abEquiv Y).functor ≅
      (abEquiv X).functor ⋙ pushAb f :=
  Geom.Models.pushAbIso.{1,1,0} (models f) (topology_eq X) (topology_eq Y)

abbrev pullAbIso :
    (abEquiv Y).functor ⋙ pullAb f ≅
      (map f).pullAbFunctor ⋙ (abEquiv X).functor :=
  Geom.Models.pullbackAbIso.{1,1,0} (models f) (topology_eq X) (topology_eq Y)

/- Explicitly composing equivalences with change of charts. -/
section Composition
universe u
attribute [local implicit_reducible] Geom.pullAb Geom.pullSh

variable {R : Site} {S : Site} {T : Site} (i : Geom S T) (j : Geom R S)

lemma sheetsId {A : S.pt → Type*} {a b : Sheets A} (e : a = b) :
    a.Map b (fun _ x => x) := e ▸ Sheets.Map.id _

def composeAb : (i.comp j).pullAbFunctor ≅ i.pullAbFunctor ⋙ j.pullAbFunctor :=
  NatIso.ofComponents (fun A => {
    hom := ⟨fun _ => .id _, sheetsId (i.pull_comp j A.sheets)⟩
    inv := ⟨fun _ => .id _, sheetsId (i.pull_comp j A.sheets).symm⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }) (fun _ => rfl)

def idAb (S : Site) : (Geom.id S).pullAbFunctor ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => {
    hom := ⟨fun _ => .id _, sheetsId (Geom.pull_id A.sheets)⟩
    inv := ⟨fun _ => .id _, sheetsId (Geom.pull_id A.sheets).symm⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }) (fun _ => rfl)

def inverseAb (k : Geom T S) (e : i.comp k = .id _) :
    i.pullAbFunctor ⋙ k.pullAbFunctor ≅ 𝟭 _ :=
  (composeAb i k).symm ≪≫ eqToIso (by rw [e]) ≪≫ idAb T

def rechartAb (X : Scheme.{0}) : AbSh.{_,u} (EtSite X) ≌ AbSh (site X) :=
  CategoryTheory.Equivalence.mk _ _
    (inverseAb _ _ (send_recv X)).symm (inverseAb _ _ (recv_send X))

def compose : (i.comp j).pullFunctor ≅ i.pullFunctor ⋙ j.pullFunctor :=
  NatIso.ofComponents (fun A => {
    hom := ⟨_, sheetsId (i.pull_comp j A.sheets)⟩
    inv := ⟨_, sheetsId (i.pull_comp j A.sheets).symm⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }) (fun _ => rfl)

def identity (S : Site) : (Geom.id S).pullFunctor ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => {
    hom := ⟨_, sheetsId (Geom.pull_id A.sheets)⟩
    inv := ⟨_, sheetsId (Geom.pull_id A.sheets).symm⟩
    hom_inv_id := rfl
    inv_hom_id := rfl }) (fun _ => rfl)

def inverse (k : Geom T S) (e : i.comp k = .id _) :
    i.pullFunctor ⋙ k.pullFunctor ≅ 𝟭 _ :=
  (compose i k).symm ≪≫ eqToIso (by rw [e]) ≪≫ identity T

def rechart (X : Scheme.{0}) : Sh.{_,u} (EtSite X) ≌ Sh (site X) :=
  CategoryTheory.Equivalence.mk _ _
    (inverse _ _ (send_recv X)).symm (inverse _ _ (recv_send X))

end Composition

/-- Equivalence with Mathlib sheaves. -/
def equiv (X : Scheme.{0}) : Sh.{_,1} (EtSite X) ≌ Sheaf X.smallEtaleTopology (Type 1) :=
  (rechart X).trans (shEquiv X)

/-- Equivalence with Mathlib abelian sheaves. -/
def equivAb (X : Scheme.{0}) :
    AbSh.{_,1} (EtSite X) ≌ Sheaf X.smallEtaleTopology AddCommGrpCat.{1} :=
  (rechartAb X).trans (abEquiv X)

open CategoryTheory.Functor

def rechartAb_pullIso :
    (send Y).pullAbFunctor ⋙ (map f).pullAbFunctor ≅
      (EtSite.map f).pullAbFunctor ⋙ (send X).pullAbFunctor :=
  (composeAb _ _).symm ≪≫ eqToIso (by rw [send_map]) ≪≫ composeAb _ _

/-- Identification of pullback functors via equivalences in `equivAb`. -/
def equivAb_pullIso :
    (equivAb Y).functor ⋙ pullAb f ≅
      (EtSite.map f).pullAbFunctor ⋙ (equivAb X).functor :=
  Functor.associator (send Y).pullAbFunctor (abEquiv Y).functor (pullAb f) ≪≫
    isoWhiskerLeft _ (pullAbIso f) ≪≫
    (Functor.associator ..).symm ≪≫ isoWhiskerRight (rechartAb_pullIso f) _ ≪≫ Functor.associator ..

end OAI.NumberTheory.Transcendence.EtID
