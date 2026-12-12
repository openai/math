module

public import OAI.NumberTheory.Transcendence.Geo.TopSite.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Compute
public import OAI.NumberTheory.Transcendence.Geo.Topos.RpushCart
public import OAI.NumberTheory.Transcendence.Geo.Topos.ProductShape

/-!
# Proper excision on topological spaces

An excision square with all maps proper separated gives a homotopy
cartesian square on cohomology. The coefficients need only be compatible
for both horizontal maps and for one vertical map over the complement.
This includes the following detection principle:
for a morphism of coefficients that is a quasi-isomorphism off a
closed set, the induced square of cohomology on ambient and closed
set is homotopy cartesian.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open Topology Function Set

variable {X Y Z W : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

-- Quick proof in this setting with flabby
private lemma via_flabby {A : CxSh (TopSite X)} (ha : A.BoundedBelow)
    (f : Geom (TopSite X) (TopSite Y)) :
    (f.leray A).Qiso :=
  ((A.flabby_god.push f).qiso_intoRsections (ha.Rpush f)).comp
    (f.globalToPush_qiso A.god)

namespace CxSh.Arrow

variable {A : CxSh (TopSite X)} {B : CxSh (TopSite Z)}
  {C : CxSh (TopSite Y)} {D : CxSh (TopSite W)}

lemma RpushOver_app_qiso_proper (t : A.Arrow B)
    {a : Geom (TopSite X) (TopSite Y)} {g : Geom (TopSite Z) (TopSite Y)}
    (w : g = a.comp t.base)
    (ha : IsProperMap a) (hg : IsProperMap g)
    (ha' : IsSeparatedMap a) (hg' : IsSeparatedMap g)
    (hA : A.BoundedBelow) (hB : B.BoundedBelow)
    (y : Y)
    (ht : ∀ z, g z = y → (t.app z).Qiso)
    (he : ∀ x, a x = y → ∃! z, t.base z = x) :
    ((t.RpushOver w).app y).Qiso := by
  subst g
  refine t.Rpush_app_qiso_proper (Geom.id_comp _) ha hg ha' hg' y ?_ hA hB ht
  refine ⟨fun _ h => h, fun z hz _ _ e => (he (t.base z) hz).unique rfl e.symm, ?_⟩
  intro x hx
  obtain ⟨z,rfl,-⟩ := he x hx
  exact ⟨z,hx,rfl⟩

lemma proper_excision
    {t : A.Arrow B} {l : A.Arrow C} {r : B.Arrow D} {b : C.Arrow D}
    (sq : r.comp t = b.comp l)
    (e : Excises r.base b.base t.base l.base)
    (hi : IsProperMap t.base) (hj : IsProperMap b.base)
    (hf : IsProperMap l.base) (hf' : IsSeparatedMap l.base)
    (ha : A.BoundedBelow) (hz : B.BoundedBelow)
    (hy : C.BoundedBelow) (hw : D.BoundedBelow)
    (ht : t.Qiso) (hb : b.Qiso)
    (hl : ∀ y ∉ range b.base, (l.app y).Qiso) :
    Cx.IsCart t.rg l.rg r.rg b.rg := by
  let a := Geom.id (TopSite X)
  let d := l.base.comp b.base
  have pa : IsProperMap a := isProperMap_id
  have sa : IsSeparatedMap a := injective_id.isSeparatedMap
  have si := e.mono.isSeparatedMap
  have pd : IsProperMap d := hf.comp hj
  have sd : IsSeparatedMap d := hf'.comp_right b.base.continuous e.mono'
  have wt : t.base = a.comp t.base := (Geom.id_comp _).symm
  have wl : l.base = a.comp l.base := (Geom.id_comp _).symm
  have wr : d = t.base.comp r.base := congrArg base sq.symm
  have wb : d = l.base.comp b.base := rfl
  refine isCart_rg_of_leray sq wt wl wr wb
    (via_flabby ha _) (via_flabby hz _) (via_flabby hy _) (via_flabby hw _) (fun x => ?_)
  have w := fiber.sq_stalk (RpushOver_square sq wt wl wr wb) x
  by_cases hx : x ∈ range t.base
  · refine Cx.IsCart.of_horiz w
      (t.RpushOver_app_qiso_proper wt pa hi sa si ha hz x (fun z _ => ht z) ?_)
      (b.RpushOver_app_qiso_proper wb hf pd hf' sd hy hw x (fun z _ => hb z) ?_)
    · rintro x' rfl
      obtain ⟨z,hz⟩ := hx
      exact ⟨z,hz,fun _ h => e.mono (h.trans hz.symm)⟩
    · rintro y rfl
      obtain ⟨z,rfl⟩ := (e.mem_iff y).mpr hx
      exact ⟨z,rfl,fun _ h => e.mono' h⟩
  · refine Cx.IsCart.of_vert w
      (l.RpushOver_app_qiso_proper wl pa hf sa hf' ha hy x ?_ ?_)
      (r.RpushOver_app_qiso_proper wr hi pd si sd hz hw x ?_ ?_)
    · rintro y rfl
      exact hl y (mt (e.mem_iff y).mp hx)
    · rintro x' rfl
      exact e.lifts _ hx
    · rintro z rfl
      exact (hx ⟨_,e.comm z⟩).elim
    · rintro z rfl
      exact (hx ⟨_,rfl⟩).elim

lemma closed_excision {C : CxSh (TopSite X)} {D : CxSh (TopSite Z)}
    {t : A.Arrow B} {l : A.Hom C} {r : B.Hom D} {b : C.Arrow D}
    (sq : r.arrow.comp t = b.comp l.arrow)
    (hi : IsClosedEmbedding t.base)
    (ha : A.BoundedBelow) (hz : B.BoundedBelow)
    (hy : C.BoundedBelow) (hw : D.BoundedBelow)
    (ht : t.Qiso) (hb : b.Qiso)
    (hl : ∀ x ∉ range t.base, (l.app x).Qiso) :
    Cx.IsCart t.rg l.rg r.rg b.rg := by
  have he : b.base = t.base := by
    have h : (Geom.id _).comp b.base = t.base.comp (.id _) :=
      congrArg base sq.symm
    rwa [Geom.id_comp, Geom.comp_id] at h
  rw [← Hom.rg_arrow, ← Hom.rg_arrow]
  refine proper_excision sq ?_ hi.isProperMap (he ▸ hi.isProperMap) isProperMap_id
    injective_id.isSeparatedMap ha hz hy hw ht hb (he ▸ hl)
  rw [he]
  exact ⟨fun _ => rfl,hi.injective,hi.injective,fun z _ e => ⟨z,rfl,e⟩,
    fun x _ => ⟨x,rfl,fun _ h => h⟩⟩

end CxSh.Arrow

namespace Geom

lemma closed_excision (i : Geom (TopSite Z) (TopSite X)) (hi : IsClosedEmbedding i)
    {A : CxSh (TopSite X)} {C : CxSh (TopSite X)}
    (ha : A.BoundedBelow) (hc : C.BoundedBelow) (u : A.Hom C)
    (hu : ∀ x ∉ range i, (u.app x).Qiso) :
    Cx.IsCart (i.pullCxArrow A).rg u.rg (i.pullCxHom u).rg (i.pullCxArrow C).rg :=
  CxSh.Arrow.closed_excision (i.pullCxArrow_square u) hi ha
    (by obtain ⟨n,h⟩ := ha; exact ⟨n,fun _ => h _⟩)
    hc (by obtain ⟨n,h⟩ := hc; exact ⟨n,fun _ => h _⟩)
    (fun _ => Cx.Hom.qiso_id) (fun _ => Cx.Hom.qiso_id) hu

end Geom

end OAI.NumberTheory.Transcendence
