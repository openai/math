module

public import OAI.NumberTheory.Transcendence.Geo.TopSite.Acyclic
public import OAI.NumberTheory.Transcendence.Geo.ModSh.IsPushTop
public import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChange
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.SeparatedMap

/-!
# Flabby sheaves under proper separated maps

The push stalk can be computed by sections on the fiber. For flabby
terms, we prove this using global sections: both are the quotient of
global sections by the same relation (equal on fiber). Also, the
restriction to the fiber is soft.

Our principal result `push_app_qiso_proper` is set up for proper base
change. Consider a commutative square

```
    X' ---> X
    |       |
    v       v
    Y' ---> Y
```

with both vertical maps proper and separated. Suppose that at `q` on
`Y'` mapping to `p` on `Y` we get a bijection of fibers. Then for bounded
below flabby complexes on `X` and `X'` and an arrow between them inducing
quasi-isomorphisms on stalks at points of those fibers, the induced arrow
on pushforwards gives a quasi-isomorphism taking stalks at `p` and `q`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function Set Topology

namespace Cx.Hom

variable {A : Cx} {B : Cx} {C : Cx}

lemma exists_factor {u : A ⟶ₖ B} {v : A ⟶ₖ C} (hu : ∀ i, Surjective (u.f i))
    (h : ∀ i a a', u.f i a = u.f i a' → v.f i a = v.f i a') :
    ∃ e : B ⟶ₖ C, e.comp u = v := by
  let f i b := v.f i ((hu i b).choose)
  have e i a : f i (u.f i a) = v.f i a := h i _ _ (hu i _).choose_spec
  let g : B ⟶ₖ C := {
    f i := {
      toFun := f i
      map_zero' := by rw [← map_zero (u.f i), e, map_zero]
      map_add' := by
        intro a b
        obtain ⟨a,rfl⟩ := hu i a
        obtain ⟨b,rfl⟩ := hu i b
        rw [← map_add, e, e, e, map_add] }
    comm {i j} d b := by
      obtain ⟨a,rfl⟩ := hu i b
      change C.d d (f i (u.f i a)) = f j _
      rw [u.comm, e, e, v.comm] }
  exact ⟨g, ext e⟩

lemma exists_iso_factor {u : A ⟶ₖ B} {v : A ⟶ₖ C} (hu : ∀ i, Surjective (u.f i))
    (hv : ∀ i, Surjective (v.f i))
    (h : ∀ i a a', u.f i a = u.f i a' ↔ v.f i a = v.f i a') :
    ∃ e : B ⟶ₖ C, e.comp u = v ∧ ∀ i, Bijective (e.f i) := by
  obtain ⟨e,rfl⟩ := exists_factor hu fun i a a' => (h i a a').mp
  refine ⟨e, rfl, fun i => ⟨?_,?_⟩⟩
  · intro a b
    obtain ⟨a,rfl⟩ := hu i a
    obtain ⟨b,rfl⟩ := hu i b
    exact (h i a b).mpr
  · intro c
    obtain ⟨a,rfl⟩ := hv i c
    exact ⟨_,rfl⟩

end Cx.Hom

namespace Geom

/-- Restrict globals, getting a pushforward germ. -/
def pushGEval {S : Site} {T : Site} (f : Geom S T) (A : CxSh S) (p : T.pt) :
    A.globalCx ⟶ₖ (f.pushCx A).stalk p :=
  ((f.pushCx A).gEval p).comp (f.globalToPush A)

lemma pushGEval_natural {S : Site} {T : Site} {S' : Site} {T' : Site}
    {A : CxSh S} {B : CxSh S'}
    (u : A.Arrow B) (f : Geom S T) (g : Geom S' T') (i : Geom T' T)
    (w : i.comp g = f.comp u.base) (q : T'.pt) :
    ((u.push f g i w).app q).comp (f.pushGEval A (i q)) =
      (g.pushGEval B q).comp u.global := by
  unfold pushGEval
  rw [Cx.Hom.comp_assoc _ (g.globalToPush B), ← u.globalToPush w]
  rfl

end Geom

variable {X Y X' Y' K : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
  [TopologicalSpace K]

open TopSite

namespace CxSh

variable {A : CxSh (TopSite X)} {B : CxSh (TopSite X')}

namespace Flabby

lemma surj_pushGEval (ha : A.Flabby) (f : Geom (TopSite X) (TopSite Y))
    (p : Y) (i) : Surjective ((f.pushGEval A p).f i) := by
  intro z
  obtain ⟨s,rfl⟩ := (ha.push f).gEval_surjective p i z
  exact ⟨(f.pushGlobalCx A).f i s, congrArg (((f.pushCx A).gEval p).f i)
     (Cx.Hom.congr_f (f.globalToPush_push A) s)⟩

end Flabby
end CxSh

namespace Geom

lemma counit_pushGEval (f : Geom (TopSite X) (TopSite Y)) (A : CxSh (TopSite X)) (x : X) :
    ((f.counitCx A).app x).comp (f.pushGEval A (f x)) = A.gEval x :=
  calc
    _ = (A.gEval x).comp ((f.pushGlobalCx A).comp (f.globalToPush A)) := rfl
    _ = _ := by rw [pushGlobal_toPush, Cx.Hom.comp_id]

lemma pushGEval_eq_iff (f : Geom (TopSite X) (TopSite Y)) (hf : IsClosedMap f)
    (A : CxSh (TopSite X)) (p : Y) (i) (s t : A.globalCx.E i) :
    (f.pushGEval A p).f i s = (f.pushGEval A p).f i t ↔
      ∀ x, f x = p → (A.gEval x).f i s = (A.gEval x).f i t := by
  constructor
  · rintro e x rfl
    rw [← f.counit_pushGEval, Cx.Hom.comp_f, AddMonoidHom.comp_apply, e]
    rfl
  · intro h
    let V : Set X := {x | (A.gEval x).f i s = (A.gEval x).f i t}
    have hv : IsOpen V := isOpen_iff_mem_nhds.mpr fun x hx =>
      ((CxSh.global_gEval s).regAt x).eventuallyEq ((CxSh.global_gEval t).regAt x) hx
    let U : TopologicalSpace.Opens Y := ⟨_, (hf _ hv.isClosed_compl).isOpen_compl⟩
    have hp : p ∈ U := by rintro ⟨x,hx,e⟩; exact hx (h x e)
    let sec (s : A.globalCx.E i) : ((f.pushCx A).sheets i).Sec U :=
      Sheets.mkSec _ _ (CxSh.global_gEval ((f.globalToPush A).f i s) U)
    have e : sec s = sec t := ((f.isPush_counit (A.sheets i)).bijective_topSec U).injective (by
      ext x hx
      have ex : x ∈ V := by by_contra hn; exact hx.down ⟨x,hn,rfl⟩
      exact ((Cx.Hom.congr_f (f.counit_pushGEval A x) s).trans ex).trans
        (Cx.Hom.congr_f (f.counit_pushGEval A x) t).symm)
    exact congrArg (fun z => z.app p ⟨hp⟩) e

end Geom

namespace CxSh

variable {A : CxSh (TopSite X)} {B : CxSh (TopSite X')}
variable {f : Geom (TopSite X) (TopSite Y)} {g : Geom (TopSite X') (TopSite Y')}
variable {k : C(K,X)}

private lemma fiber_pair (hf : IsSeparatedMap f) (p : Y) :
    (f ⁻¹' {p}).PairwiseDisjoint 𝓝 := by
  intro x hx y hy hxy
  obtain ⟨s,t,hs,ht,hx,hy,e⟩ := hf x y ((show f x = p from hx).trans
    (show f y = p from hy).symm) hxy
  exact Filter.disjoint_of_disjoint_of_mem e (hs.mem_nhds hx) (ht.mem_nhds hy)

private lemma fiber_t2 (hf : IsSeparatedMap f) (p : Y) : T2Space (f ⁻¹' {p}) := by
  constructor
  intro x y hxy
  obtain ⟨s,t,hs,ht,hx,hy,e⟩ := hf x y ((show f x = p from x.prop).trans
    (show f y = p from y.prop).symm) (mt Subtype.ext hxy)
  exact ⟨_,_,hs.preimage continuous_subtype_val, ht.preimage continuous_subtype_val,
    hx, hy, e.preimage _⟩

private lemma fiber_embedding [CompactSpace K] (hf : IsSeparatedMap f) (p : Y)
    (hi : Injective k) (hk : range k = f ⁻¹' {p}) : IsEmbedding k := by
  have := fiber_t2 hf p
  have hy (x) : k x ∈ f ⁻¹' {p} := hk ▸ (mem_range_self x : k x ∈ range k)
  have h := IsEmbedding.subtypeVal.comp ((k.continuous.subtype_mk hy).isClosedEmbedding
    (fun _ _ e => hi (congrArg Subtype.val e))).isEmbedding
  exact h

namespace Flabby

lemma pull_soft [CompactSpace K] (ha : A.Flabby) (hi : IsEmbedding k)
    (hd : (range k).PairwiseDisjoint 𝓝) :
    ((TopSite.map k).pullCx A).Soft :=
  fun j => (ha j).pull_soft k hi hd

lemma surj_global_pull [CompactSpace K] (ha : A.Flabby) (hi : IsEmbedding k)
    (hd : (range k).PairwiseDisjoint 𝓝) (j) :
    Surjective (((TopSite.map k).pullCxArrow A).global.f j) := by
  intro s
  obtain ⟨t,ht,e⟩ := Sheets.exists_on_image k hi ((global_gEval s).on univ)
  rw [image_univ] at ht
  obtain ⟨a,h,e'⟩ := ((ha j).extends_compact (isCompact_range k.continuous) hd).on ht
  exact ⟨Sheets.mkGlobal _ a h, section_ext fun x _ => (e' _ ⟨x,rfl⟩).trans (e x)⟩

lemma fiber_iso [CompactSpace K] (ha : A.Flabby) (hf : IsClosedMap f)
    (p : Y) (hi : IsEmbedding k) (hd : (range k).PairwiseDisjoint 𝓝)
    (hk : range k = f ⁻¹' {p}) :
    ∃ e : (f.pushCx A).stalk p ⟶ₖ ((TopSite.map k).pullCx A).globalCx,
      e.comp (f.pushGEval A p) = ((TopSite.map k).pullCxArrow A).global ∧
        ∀ j, Bijective (e.f j) := by
  refine Cx.Hom.exists_iso_factor (ha.surj_pushGEval f p)
    (ha.surj_global_pull hi hd) fun j s t => ?_
  rw [f.pushGEval_eq_iff hf]
  change (∀ x ∈ f ⁻¹' {p}, _) ↔ _
  rw [← hk]
  constructor
  · exact fun h => section_ext fun y _ => h _ ⟨y,rfl⟩
  · rintro h _ ⟨y,rfl⟩
    exact congrArg ((((TopSite.map k).pullCx A).gEval y).f j) h

end Flabby

namespace Arrow

variable {i : Geom (TopSite Y') (TopSite Y)}

/-- Restrict an arrow to a common space. -/
def restrictTo {S : Site} {T : Site} {R : Site}
    {A : CxSh S} {B : CxSh T} (u : A.Arrow B) (k : Geom R T) :
    ((u.base.comp k).pullCx A).Hom (k.pullCx B) where
  app p := u.app (k p)
  map j := by
    change ((u.base.comp k).pullSheets (A.sheets j)).Map _ _
    rw [Geom.pull_comp]
    exact k.pull_map (u.map j)

private lemma restrict_aux [ParacompactSpace K] [RegularSpace K] (u : A.Arrow B)
    (ha : A.BoundedBelow) (hb : B.BoundedBelow)
    (a : Geom (TopSite K) (TopSite X)) (b : Geom (TopSite K) (TopSite X'))
    (e : a = u.base.comp b) (h : (a.pullCx A).Soft) (h' : (b.pullCx B).Soft)
    (hu : ∀ x, (u.app (b x)).Qiso) :
    ∃ v : (a.pullCx A).globalCx ⟶ₖ (b.pullCx B).globalCx,
      v.Qiso ∧ v.comp (a.pullCxArrow A).global = (b.pullCxArrow B).global.comp u.global := by
  subst a
  obtain ⟨n,ha⟩ := ha
  obtain ⟨m,hb⟩ := hb
  exact ⟨(u.restrictTo b).onGlobal,
    h.global_qiso h' ⟨n,fun _ => ha _⟩ ⟨m,fun _ => hb _⟩ hu, rfl⟩

lemma push_app_qiso_proper
    (u : A.Arrow B) (w : i.comp g = f.comp u.base)
    (hf : IsClosedMap f) (hg : IsProperMap g)
    (hf' : IsSeparatedMap f) (hg' : IsSeparatedMap g)
    (q : Y') (e : BijOn u.base (g ⁻¹' {q}) (f ⁻¹' {i q}))
    (ha : A.BoundedBelow) (hb : B.BoundedBelow)
    (ha' : A.Flabby) (hb' : B.Flabby)
    (hu : ∀ x, g x = q → (u.app x).Qiso) :
    ((u.push f g i w).app q).Qiso := by
  let K : Set X' := g ⁻¹' {q}
  have : CompactSpace K := isCompact_iff_compactSpace.mp (hg.isCompact_preimage isCompact_singleton)
  have : T2Space K := fiber_t2 hg' _
  let b : C(K,X') := ⟨_,continuous_subtype_val⟩
  let a : C(K,X) := ⟨_,u.base.continuous.comp b.continuous⟩
  have rb : range b = K := Subtype.range_val
  have ra : range a = f ⁻¹' {i q} := by
    change range (u.base ∘ b) = _
    rw [range_comp, rb]
    exact e.image_eq
  have eb : IsEmbedding b := .subtypeVal
  have ea : IsEmbedding a := fiber_embedding hf' _ (fun x y h =>
    Subtype.ext (e.injOn x.property y.property h)) ra
  have db : (range b).PairwiseDisjoint 𝓝 := rb.symm ▸ fiber_pair hg' q
  have da : (range a).PairwiseDisjoint 𝓝 := ra.symm ▸ fiber_pair hf' (i q)
  obtain ⟨v,hv,cv⟩ := u.restrict_aux ha hb (TopSite.map a) (TopSite.map b)
    (TopSite.geom_ext fun _ => rfl) (ha'.pull_soft ea da) (hb'.pull_soft eb db)
    (fun x => hu _ x.property)
  obtain ⟨ja,ca,qa⟩ := ha'.fiber_iso hf _ ea da ra
  obtain ⟨jb,cb,qb⟩ := hb'.fiber_iso hg.isClosedMap _ eb db rb
  apply (jb.qiso_of_bijective qb).cancel_left
  suffices jb.comp ((u.push f g i w).app q) = v.comp ja from
    this.symm ▸ hv.comp (ja.qiso_of_bijective qa)
  have he : (jb.comp ((u.push f g i w).app q)).comp (f.pushGEval A (i q)) =
      (v.comp ja).comp (f.pushGEval A (i q)) := by
    rw [Cx.Hom.comp_assoc, Geom.pushGEval_natural, ← Cx.Hom.comp_assoc, cb,
      Cx.Hom.comp_assoc v, ca, cv]
  refine Cx.Hom.ext fun j z => ?_
  obtain ⟨s,rfl⟩ := ha'.surj_pushGEval f (i q) j z
  exact Cx.Hom.congr_f he s

end Arrow
end CxSh
end OAI.NumberTheory.Transcendence
