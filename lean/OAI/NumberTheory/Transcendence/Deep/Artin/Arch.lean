module

public import OAI.NumberTheory.Transcendence.Deep.Et.Site
public import OAI.NumberTheory.Transcendence.Geo.Topos.OverMap
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Total
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The comparison morphism

We construct the geometric morphisms (with specified maps on points) from
the site of absolute complex points, or of any space mapping there,
to the small étale site. On charts of the latter, this is given by
continuous lifting through a local homeomorphism.

* `Arch X`
* `Arch.rel π s` for the analytification `π.An s`
* `Arch.via f` for `f : C(T, X.pt ℂ)`

These are natural for squares involving both continuous and scheme maps.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

/-- Input on analytification. -/
class EtaleAnFacts : Prop where
  isLocalHomeomorph_pt {X Y : Scheme.{0}} (f : X ⟶ Y) [Etale f] :
    IsLocalHomeomorph (f.pt : X.pt ℂ → _)

private theorem by_epi {S : Site} {A : S.pt → Type*} {B : S.pt → Type*} {C : S.pt → Type*}
    {a : Sheets A} {b : Sheets B} {c : Sheets C}
    {f : ∀ p, A p → B p} {g : ∀ p, B p → C p}
    (hf : a.Map b f) (h : ∀ p, Function.Surjective (f p))
    (hg : a.Map c (fun p x => g p (f p x))) :
    b.Map c g := by
  intro U s hs
  apply c.locality
  intro p x
  obtain ⟨v, hv⟩ := h p (s p x)
  obtain ⟨V, y, i, rfl, t, ht, rfl⟩ := a.exists_good_over x v
  obtain ⟨W, z, j, rfl, e⟩ := b.local_eq (hf ht) (hs.res i) y hv
  refine ⟨W, z, j ≫ i, S.map_comp .., ((hg ht).res j).congr fun q w => ?_⟩
  rw [S.map_comp]
  exact congrArg (g q) (e q w)

variable {X Y S S' : Scheme.{0}}
  {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']

namespace Arch

abbrev toGeomPt (x : X.pt ℂ) : X.GeomPt := .of x.hom

/-- Lifts at a complex point are the fiber on complex points. -/
def liftEquiv (u : Y ⟶ X) (x : X.pt ℂ) :
    (toGeomPt x).Lift u ≃ {y : Y.pt ℂ // u.pt y = x} where
  toFun t := ⟨⟨t.hom⟩, Scheme.pt.ext t.fac⟩
  invFun y := ⟨y.val.hom, congrArg Scheme.pt.hom y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [EtaleAnFacts]

/-- The comparison to the étale site from a family of complex points. -/
@[implicit_reducible]
def via (f : C(T, X.pt ℂ)) : Geom (TopSite T) (EtSite X) where
  pt x := toGeomPt (f x)
  over U := Sheets.ofLift (EtaleAnFacts.isLocalHomeomorph_pt U.hom)
    f (fun x => liftEquiv U.hom (f x))
  map i _ _ h := i.left.continuous_pt.comp h

theorem via_pt (f : C(T, X.pt ℂ)) (x : T) :
    via f x = toGeomPt (f x) := rfl

theorem via_good {f : C(T, X.pt ℂ)} {U : X.EtChart} {V : TopologicalSpace.Opens T}
    {s : (TopSite T).Fam (fun x => (toGeomPt (f x)).Lift U.hom) V} :
    ((via f).over U).Good s ↔
      Continuous (fun x : V => (⟨(s x ⟨x.property⟩).hom⟩ : U.left.pt ℂ)) :=
  Iff.rfl

theorem via_pre (f : C(T, X.pt ℂ)) (g : C(T', T)) :
    (via f).comp (TopSite.map g) = via (f.comp g) := by
  refine Geom.ext (fun _ => rfl) (fun U => ?_)
  have he : (TopSite.map g).pullSheets ((via f).over U) = (via (f.comp g)).over U :=
    Sheets.pull_ofLift (EtaleAnFacts.isLocalHomeomorph_pt U.hom)
      f (fun x => liftEquiv U.hom (f x)) g
  change ((TopSite.map g).pullSheets ((via f).over U)).Map _ (fun _ x => x)
  rw [he]
  exact Sheets.Map.id _

theorem via_post (f : C(T, X.pt ℂ)) (g : X ⟶ Y) :
    (OverSite.map (@Etale) EtField.sp g).comp (via f) =
      via (⟨_, g.continuous_pt.comp f.continuous⟩ : C(T, Y.pt ℂ)) := by
  refine Geom.ext (fun _ => rfl) fun V => ?_
  have sq := V.isPullback g
  refine by_epi ((via f).pullSec (OverSite.square _ sq.toCommSq)).map
    (fun _ => (OverPoint.Lift.map_bijective sq).surjective) ?_
  intro W s h
  exact (V.fst g).continuous_pt.comp (via_good.mp h)

theorem via_naturality (f : C(T, X.pt ℂ)) (f' : C(T', Y.pt ℂ))
    (g : X ⟶ Y) (c : C(T, T')) (h : ∀ x, g.pt (f x) = f' (c x)) :
    (OverSite.map (@Etale) EtField.sp g).comp (via f) = (via f').comp (TopSite.map c) := by
  rw [via_post, via_pre]
  exact congrArg via (ContinuousMap.ext h)

end Arch

variable [EtaleAnFacts]

/-- The comparison morphism from absolute complex points to the small étale site. -/
abbrev Arch (X : Scheme.{0}) : Geom (TopSite (X.pt ℂ)) (EtSite X) :=
  Arch.via (ContinuousMap.id _)

namespace Arch

theorem pt (x : X.pt ℂ) : Arch X x = toGeomPt x := rfl

theorem comp_map (f : C(T, X.pt ℂ)) : (Arch X).comp (TopSite.map f) = via f :=
  via_pre (ContinuousMap.id _) f

theorem naturality (g : X ⟶ Y) :
    (OverSite.map (@Etale) EtField.sp g).comp (Arch X) =
      (Arch Y).comp (TopSite.map ⟨g.pt, g.continuous_pt⟩) :=
  via_naturality (ContinuousMap.id _) (ContinuousMap.id _) g _ (fun _ => rfl)

/-- Restriction to the relative space (over `s`). -/
abbrev rel (π : X ⟶ S) (s : S.pt ℂ) : Geom (TopSite (π.An s)) (EtSite X) :=
  via ⟨Subtype.val, continuous_subtype_val⟩

theorem rel_pt {π : X ⟶ S} {s : S.pt ℂ} (x : π.An s) :
    rel π s x = toGeomPt x.val := rfl

theorem rel_eq (π : X ⟶ S) (s : S.pt ℂ) :
    rel π s = (Arch X).comp (TopSite.map ⟨Subtype.val, continuous_subtype_val⟩) :=
  (comp_map _).symm

theorem rel_naturality {π : X ⟶ S} {s : S.pt ℂ} {π' : Y ⟶ S'} {s' : S'.pt ℂ}
    (g : X ⟶ Y) (c : C(π.An s, π'.An s')) (h : ∀ x, g.pt x.val = (c x).val) :
    (OverSite.map (@Etale) EtField.sp g).comp (rel π s) =
      (rel π' s').comp (TopSite.map c) :=
  via_naturality ⟨Subtype.val, continuous_subtype_val⟩
    ⟨Subtype.val, continuous_subtype_val⟩ g c h

end Arch

end OAI.NumberTheory.Transcendence
