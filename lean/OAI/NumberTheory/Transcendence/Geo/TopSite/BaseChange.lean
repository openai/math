module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
public import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Proper
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug
public import OAI.NumberTheory.Transcendence.Geo.Topos.PushFiber
public import OAI.NumberTheory.Transcendence.Lefschetz.TopCart

/-!
# Proper base change

For bounded below complexes and proper separated maps.

* `CxSh.Arrow.Rpush_app_qiso_proper`: the one-fiber criterion.
* `TopCart.baseChange`: derived base change for any cartesian square.
* The map `RpushFiber` from a stalk to cohomology of the fiber is a quasi-isomorphism.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open TopSite Topology Set

variable {X Y X' Y' : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

namespace CxSh.Arrow

lemma qiso_god_app_iff {S : Site} {T : Site} {A : CxSh S} {B : CxSh T}
    (u : A.Arrow B) (ha : A.BoundedBelow) (hb : B.BoundedBelow) (p : T.pt) :
    (u.god.app p).Qiso ↔ (u.app p).Qiso :=
  (Cx.qiso_iff_square (show
      (u.god.app p).comp (A.augment.app (u.base p)) =
        (B.augment.app p).comp (u.app p)
      from eq_of_heq (app_heq_of_eq (u.augment.symm) p))
    (A.augment_qiso ha _) (B.augment_qiso hb _)).symm

variable {A : CxSh (TopSite X)} {B : CxSh (TopSite X')}
  {f : Geom (TopSite X) (TopSite Y)} {g : Geom (TopSite X') (TopSite Y')}
  {i : Geom (TopSite Y') (TopSite Y)}

lemma Rpush_app_qiso_proper
    (u : A.Arrow B) (w : i.comp g = f.comp u.base)
    (hf : IsProperMap f) (hg : IsProperMap g)
    (hf' : IsSeparatedMap f) (hg' : IsSeparatedMap g)
    (q : Y') (e : BijOn u.base (g ⁻¹' {q}) (f ⁻¹' {i q}))
    (ha : A.BoundedBelow) (hb : B.BoundedBelow)
    (hu : ∀ x, g x = q → (u.app x).Qiso) :
    ((u.Rpush f g i w).app q).Qiso :=
  u.god.push_app_qiso_proper w hf.isClosedMap hg hf' hg' q e
    ha.god hb.god A.flabby_god B.flabby_god
    (fun x hx => (u.qiso_god_app_iff ha hb x).mpr (hu x hx))

end CxSh.Arrow

namespace TopCart

lemma bijOn_fiber {j : X' → X} {g : X' → Y'} {f : X → Y} {i : Y' → Y}
    (sq : TopCart j g f i) (q : Y') :
    BijOn j (g ⁻¹' {q}) (f ⁻¹' {i q}) :=
  ⟨fun x hx => (sq.comm x).trans (congrArg i hx),
    fun x hx y hy h => sq.ext h ((show g x = q from hx).trans (show g y = q from hy).symm),
    fun x hx => by obtain ⟨y, rfl, e⟩ := sq.lift x q hx; exact ⟨y,e,rfl⟩⟩

variable {f : Geom (TopSite X) (TopSite Y)} {g : Geom (TopSite X') (TopSite Y')}
  {j : Geom (TopSite X') (TopSite X)} {i : Geom (TopSite Y') (TopSite Y)}
  {A : CxSh (TopSite X)} {B : CxSh (TopSite X')}

lemma geom_comm (sq : TopCart j g f i) : i.comp g = f.comp j :=
  geom_ext (fun x => (sq.comm x).symm)

lemma qiso_Rpush (u : A.Arrow B) (sq : TopCart u.base g f i)
    (hf : IsProperMap f) (hf' : IsSeparatedMap f)
    (ha : A.BoundedBelow) (hb : B.BoundedBelow) (hu : u.Qiso) :
    (u.Rpush f g i sq.geom_comm).Qiso :=
  fun q => u.Rpush_app_qiso_proper _ hf (sq.flip.isProperMap_f hf) hf'
    (sq.flip.isSeparatedMap_f hf') q (sq.bijOn_fiber q) ha hb (fun x _ => hu x)

/-- Proper base change for topological spaces. -/
lemma baseChange (sq : TopCart j g f i)
    (hf : IsProperMap f) (hf' : IsSeparatedMap f)
    (ha : A.BoundedBelow) : Geom.BaseChange sq.geom_comm A :=
  qiso_Rpush (j.pullCxArrow A) sq hf hf' ha
    (by obtain ⟨n,h⟩ := ha; exact ⟨n,fun _ => h _⟩)
    (fun _ => Cx.Hom.qiso_id)

end TopCart

lemma TopSite.isCenter_iff (x : X) :
    (TopSite X).IsCenter x ↔ ∀ U : TopologicalSpace.Opens X, x ∈ U → ∀ y, y ∈ U := by
  constructor
  · intro h U hx y
    obtain ⟨s,-⟩ := h U ⟨hx⟩
    exact (s y ()).down
  · intro h U z
    exact ⟨⟨fun y _ => ⟨h U z.down y⟩, fun _ _ _ => TopSite.chart_good _ _⟩, rfl⟩

lemma TopSite.isCenter_subsingleton [Subsingleton X] (x : X) : (TopSite X).IsCenter x :=
  (isCenter_iff _).mpr fun _ hx y => Subsingleton.elim x y ▸ hx

lemma Geom.toStalk_surjective_top
    (f : Geom (TopSite X) (TopSite Y)) (A : CxSh (TopSite X)) (q : Y) (n) :
    Function.Surjective ((f.toStalk A q).f n) := by
  exact A.flabby_god.surj_pushGEval f q n

namespace CxSh.Arrow

variable {A : CxSh (TopSite X)} {B : CxSh (TopSite X')}
  {f : Geom (TopSite X) (TopSite Y)}

lemma qiso_RpushFiber (u : A.Arrow B) (p : Y)
    (sq : TopCart u.base (fun _ => ()) f (fun _ => p))
    (hf : IsProperMap f) (hf' : IsSeparatedMap f)
    (ha : A.BoundedBelow) (hb : B.BoundedBelow) (hu : u.Qiso)
    (τ : (Geom.constPt (TopSite X') p).Trans (f.comp u.base)) :
    (u.RpushFiber f p τ).Qiso := by
  let g := TopSite.map (ContinuousMap.const X' ())
  let i := TopSite.map (ContinuousMap.const Unit p)
  have e : TopCart u.base g f i := sq
  have q := e.qiso_Rpush u hf hf' ha hb hu ()
  apply (g.toStalk_qiso B (isCenter_subsingleton ())).cancel_left
  have eq : (g.toStalk B ()).comp (u.RpushFiber f p τ) =
      (u.Rpush f g i e.geom_comm).app () := by
    have m : (u.RpushFiber f p τ).comp (f.toStalk A p) = u.rg :=
      u.RpushFiber_global f p τ
    have w : ((g.toStalk B ()).comp (u.RpushFiber f p τ)).comp (f.toStalk A p) =
        ((u.Rpush f g i e.geom_comm).app ()).comp (f.toStalk A p) := by
      rw [Cx.Hom.comp_assoc, m]
      exact (u.toStalk e.geom_comm ()).symm
    refine Cx.Hom.ext fun n z => ?_
    obtain ⟨a,rfl⟩ := f.toStalk_surjective_top A p n z
    exact Cx.Hom.congr_f w a
  exact eq.symm ▸ q

end CxSh.Arrow
end OAI.NumberTheory.Transcendence
