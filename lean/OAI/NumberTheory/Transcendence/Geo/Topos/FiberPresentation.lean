module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity
public import OAI.NumberTheory.Transcendence.Geo.Topos.Pull
public import OAI.NumberTheory.Transcendence.Geo.Topos.PushFiber
public import OAI.NumberTheory.Transcendence.Geo.Topos.RpushExact

/-!
# Presentation of a fiber by a tower

If the "fiber" of a map of sites has a good presentation as an inverse limit
of slices, then the restriction from the stalk of the derived pushforward is
a quasi-isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace SiteTower

open CategoryTheory
open Geom (constPt)
attribute [local implicit_reducible] Geom.id Geom.comp Sh.const

universe u v w a b
variable {I : Type w} [Preorder I] {X Y : Site}

/-- Base for a tower: all stages compatibly mapped to the same site. -/
structure Based (T : SiteTower I) (k : Geom T.tip X) where
  base i : Geom (T.obj i) X
  step {i j} (h : i ≤ j) : (base i).comp (T.step h) = base j
  proj i : (base i).comp (T.proj i) = k

namespace Based

open CxSh.Arrow

variable {T : SiteTower.{u,v} I}
  {A : CxSh X} {B : CxSh T.tip}

variable {k : Geom T.tip X}

@[implicit_reducible]
def stepArrow (e : T.Based k) (A : CxSh X) {i j : I} (h : i ≤ j) :
    ((e.base i).pullCx A).Arrow ((e.base j).pullCx A) :=
  ((e.base i).isPull_pullCxArrow A).factor ((e.base j).pullCxArrow A) _ (e.step h).symm


theorem step_comp (e : T.Based k) (A : CxSh X) {i j : I} (h : i ≤ j) :
    (e.stepArrow A h).comp ((e.base i).pullCxArrow A) = (e.base j).pullCxArrow A :=
  IsPull.factor_comp ..

variable (u : A.Arrow B)

@[implicit_reducible]
def projArrow (e : T.Based u.base) (i : I) :
    ((e.base i).pullCx A).Arrow B :=
  ((e.base i).isPull_pullCxArrow A).factor u _ (e.proj i).symm

theorem proj_comp (e : T.Based u.base) (i : I) :
    (e.projArrow u i).comp ((e.base i).pullCxArrow A) = u :=
  IsPull.factor_comp ..

@[implicit_reducible]
def pullSys (e : T.Based u.base) : Sys T where
  obj i := (e.base i).pullCx A
  tip := B
  step' h := (e.stepArrow A h).hom
  proj' i := (e.projArrow u i).hom
  step_refl' i := by
    change e.stepArrow A _ = _
    exact ((e.base i).isPull_pullCxArrow A).cancel (T.step_refl i)
      (by rw [step_comp, id_comp])
  step_trans' {i j k} h g := by
    change e.stepArrow A _ = (e.stepArrow A g).comp (e.stepArrow A h)
    exact ((e.base i).isPull_pullCxArrow A).cancel (T.step_trans h g)
      (by rw [step_comp, comp_assoc, step_comp, step_comp])
  step_proj' {i j} h := by
    change (e.projArrow u j).comp (e.stepArrow A h) = e.projArrow u i
    exact ((e.base i).isPull_pullCxArrow A).cancel (T.step_proj h)
      (by rw [comp_assoc, step_comp, proj_comp, proj_comp])

theorem isPull_step (e : T.Based k) (A : CxSh X) {i j : I} (h : i ≤ j) :
    (e.stepArrow A h).IsPull :=
  IsPull.isPull_factor _ _ _ _ (Geom.isPull_pullCxArrow _ _)

theorem qiso_proj (e : T.Based u.base) (hu : u.Qiso) (i : I) :
    (e.projArrow u i).Qiso := by
  have : ((e.base i).pullCxArrow A).Qiso := fun _ => Cx.Hom.qiso_id
  exact this.cancel_right (by rwa [proj_comp])

end Based

namespace Based

variable [Nonempty I]
  {T : SiteTower.{u,v} I} {A : CxSh.{_,a} X} {B : CxSh.{v,b} T.tip}
  (u : A.Arrow B)

theorem isHColim (e : T.Based u.base) (h : IsContinuous.{u,v,w,a,b} T)
    (ha : A.BoundedBelow) (hb : B.BoundedBelow) (hu : u.Qiso) :
    Cx.IsHColim (fun _ _ g => (e.stepArrow A g).rg)
      (fun i => (e.projArrow u i).rg) := by
  obtain ⟨d, ha⟩ := ha
  obtain ⟨d', hb⟩ := hb
  exact h (e.pullSys u) (min d d')
    ⟨fun _ _ _ m => ha _ _ (m.trans_le (min_le_left ..)),
     fun _ _ m => hb _ _ (m.trans_le (min_le_right ..))⟩
    (Sys.onStalks_of_qiso _ (e.qiso_proj u hu))

end Based

/-- Presentation data:

* base arrows to `X`, compatible with the tower and its tip map `k`;
* a collection of neighborhoods `(U i, t i)` of `p`, such that every
  neighborhood admits a map from one of these;
* the arrows to `X` lift to `f`-pullbacks of the neighborhoods;
* compatibilities (the one for a step includes existence of a map
  of neighborhoods for the step).

To apply the result, require that these lifts (`piece i`) induce
quasi-isomorphisms on derived sections.
-/
structure FiberPresentation (T : SiteTower I) (f : Geom X Y)
    (p : Y.pt) (k : Geom T.tip X) (τ : (constPt T.tip p).Trans (f.comp k))
    extends T.Based k where
  U : I → Y.Obj
  t : ∀ i, Y.ptOver (U i) p
  cover (V : Y.Obj) (x : Y.ptOver V p) :
    ∃ i, ∃ g : U i ⟶ V, Y.map g p (t i) = x
  piece i : Sh.Piece (base i) (f.overSh (U i)) (Sh.const (T.obj i) Unit)
  compat_proj i (z : T.tip.pt) :
    (piece i).total ⟨T.proj i z, ()⟩ = ⟨k z, (τ.app z).on (t i)⟩
  compat_step {i j : I} (h : i ≤ j) :
    ∃ g : U j ⟶ U i, Y.map g p (t j) = t i ∧
      ∀ z, (piece i).total ⟨T.step h z, ()⟩ =
        ⟨base j z, Y.map g _ ((piece j).app z ())⟩

namespace FiberPresentation

open CxSh.Arrow

private theorem congr_total {A : CxSh X} {B : CxSh Y} {U : Sh X} {V : Sh Y}
    {v w : A.Arrow B} {s : Sh.Piece v.base U V} {t : Sh.Piece w.base U V}
    (h : v = w) (e : ∀ x, s.total x = t.total x) :
    v.onCochains s = w.onCochains t := by
  subst w
  rw [Sh.Piece.total_injective (funext e)]

variable {T : SiteTower.{u,v} I} {f : Geom X Y} {p : Y.pt}
  {k : Geom T.tip X} {τ : (constPt T.tip p).Trans (f.comp k)}

def compare (P : T.FiberPresentation f p k τ) (A : CxSh X) (i : I) :
    A.cochains (f.overSh (P.U i)) ⟶ₖ ((P.base i).pullCx A).Rsections :=
  ((P.base i).pullCxArrow A).onCochains (P.piece i)

theorem compare_step (P : T.FiberPresentation f p k τ) (A : CxSh X)
    {i j : I} (h : i ≤ j) :
    ∃ g : P.U j ⟶ P.U i, Y.map g p (P.t j) = P.t i ∧
      (P.stepArrow A h).rg.comp (P.compare A i) =
        (P.compare A j).comp (A.god.res (f.overHom g)) := by
  obtain ⟨g,hg,e⟩ := P.compat_step h
  refine ⟨g,hg,?_⟩
  refine (onCochains_comp (P.stepArrow A h) ((P.base i).pullCxArrow A)
    (P.piece i) (.unit _ _)).symm.trans ?_
  rw [compare, ← onCochains_post]
  exact congr_total (P.step_comp A h) (fun z => e z.1)


variable {A : CxSh.{_,a} X} {B : CxSh.{v,b} T.tip}
  (u : A.Arrow B) {σ : (constPt T.tip p).Trans (f.comp u.base)}
  (P : T.FiberPresentation f p u.base σ)

theorem compare_proj (i : I) :
    (P.projArrow u i).rg.comp (P.compare A i) =
      (u.RpushFiber f p σ).comp (f.pushCxGerm A.god (P.t i)) := by
  refine (onCochains_comp (P.projArrow u i) ((P.base i).pullCxArrow A)
    (P.piece i) (.unit _ _)).symm.trans ?_
  rw [RpushFiber_germ]
  exact congr_total (P.proj_comp u i) (fun z => P.compat_proj i z.1)

variable [Nonempty I]

/-- A fiber presentation computes the stalk of derived pushforward. -/
theorem RpushFiber_qiso
    (h : IsContinuous.{u,v,w,a,b} T)
    (ha : A.BoundedBelow) (hb : B.BoundedBelow) (hu : u.Qiso)
    (hslice : ∀ i, (P.compare A i).Qiso) :
    (u.RpushFiber f p σ).Qiso := by
  intro n
  have hcol := P.isHColim u h ha hb hu n
  have comm (i : I) (s : (A.cochains (f.overSh (P.U i))).H n) :=
    Cx.Hom.congr_H (P.compare_proj u i) s
  simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] at comm
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨i, s, rfl⟩ : ∃ i, ∃ s, (f.pushCxGerm A.god (P.t i)).H n s = z := by
      obtain ⟨V, x, t, rfl⟩ := f.pushCxGerm_H_surj A.god n z
      obtain ⟨i,g,rfl⟩ := P.cover V x
      exact ⟨i, _, f.pushCxGerm_res_H A.god g (P.t i) n t⟩
    obtain ⟨j,r,hj⟩ := hcol.eq_zero ((comm i s).trans hz)
    obtain ⟨g,hg,e⟩ := P.compare_step A r
    have e' := Cx.Hom.congr_H e s
    simp only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] at e'
    have h0 := (hslice j n).1 (e'.symm.trans (hj.trans (map_zero _).symm))
    rw [← hg, ← f.pushCxGerm_res_H, h0, map_zero]
  · intro z
    obtain ⟨i,t,rfl⟩ := hcol.surj z
    obtain ⟨s,rfl⟩ := (hslice i n).2 t
    exact ⟨_, (comm i s).symm⟩


theorem RpushFiber_qiso_of_base (P' : T.FiberPresentation f p k τ)
    (h : IsContinuous.{u,v,w,a,b} T)
    (ha : A.BoundedBelow) (hb : B.BoundedBelow) (hu : u.Qiso)
    (hslice : ∀ i, (P'.compare A i).Qiso) (e : u.base = k)
    (e' : σ.cast rfl (by rw [e]) = τ) :
    (u.RpushFiber f p σ).Qiso := by
  subst k τ
  exact RpushFiber_qiso u P' h ha hb hu hslice

end FiberPresentation
end SiteTower
end OAI.NumberTheory.Transcendence
