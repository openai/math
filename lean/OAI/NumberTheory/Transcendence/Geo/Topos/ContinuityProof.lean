module

public import OAI.NumberTheory.Transcendence.Geo.Topos.ContinuityError
public import OAI.NumberTheory.Transcendence.Geo.Topos.CechNerve

/-!
# Continuity on a coherent tower

This file proves the main result of `SiteTower`, `Continuity`, using
the local-global strategy of `ContinuityError`.

* Local: stalk condition gives eventual vanishing of an error class at a
  point of the tip (i.e., in a fiber made of stalks). Vanishing spreads:
  on a chart at that stage for the first component, and a further refinement
  at the tip for the second. Use simultaneous cofinality (`germ`)
  to refine this pair, killing the error itself. Then by compactness,
  after advancing we have a finite cover killing the class.
* Global: argue by induction on degree, for all basis sheaves. Čech
  intersections are again in the basis by `inter`, so lower-degree
  error cohomology on them vanishes in the colimit. Hence by descent,
  our class vanishes in the colimit too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v w

open Sh
open Cx (fiber)

namespace Cx.fiber

variable {X : Cx} {Y : Cx} {f : X ⟶ₖ Y} {n : ℤ}

/-- Boundary criterion with the right equation stated modulo boundaries. -/
lemma bdry_left (x : (fiber f).E n) :
    (fiber f).Bdry x ↔
      ∃ y, X.d (sub_add_cancel n 1) y = fst x ∧ Y.Bdry (f.f _ y - snd x) := by
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨fst z, rfl, ⟨snd z, ?_⟩⟩
    simp
  · rintro ⟨y, h, z, hz⟩
    refine ⟨mk y z, ext h ?_⟩
    simp [hz]

lemma bdry_map_left {X' : Cx} {Y' : Cx} {g : X' ⟶ₖ Y'}
    {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} (w : g.comp a = b.comp f)
    (x : (fiber f).E n)
    {y} (hy : X.d (sub_add_cancel n 1) y = fst x)
    (h : Y'.Bdry (b.f _ (f.f _ y - snd x))) :
    (fiber g).Bdry ((map _ _ w).f n x) := by
  refine (bdry_left _).mpr ⟨a.f _ y, ?_, ?_⟩
  · rw [fst_map, Hom.comm, hy]
  · rw [snd_map, ← AddMonoidHom.comp_apply, ← Hom.comp_f, w,
      Hom.comp_f, AddMonoidHom.comp_apply, ← map_sub]
    exact h

end Cx.fiber

namespace CxSh

variable {S : Site} (A : CxSh S) {U : Sh S} {p : S.pt}

lemma spread_primitive (u : U p)
    {m n : ℤ} (e : m+1=n) (x : (A.sectionCx U).E n)
    {y} (h : (A.stalk p).d e y = (A.sectionEval U p u).f n x) :
    ∃ (T : S.Obj) (t : S.ptOver T p) (f : (S.yon T).Hom U) (z : (A.sectionCx (S.yon T)).E m),
      f p t = u ∧ (A.sectionEval _ p t).f m z = y ∧
      (A.sectionCx (S.yon T)).d e z = (A.res f).f n x := by
  obtain ⟨T, t, f, hf, rfl⟩ := U.sheets.exists_good u
  obtain ⟨T', t', i, rfl, z, hz, rfl⟩ := (A.sheets m).exists_good_over t y
  obtain ⟨V, v, j, rfl, w⟩ := (A.sheets n).local_eq
    (A.d_map e hz) (A.map_sectionEval x (hf.res i)) t' h
  exact ⟨V, v, ⟨_, ((hf.res i).res j).map⟩, A.mkSection _ (hz.res j).map, rfl, rfl,
    section_ext w⟩

lemma spread_bdry (u : U p) {n : ℤ} (x : (A.sectionCx U).E n)
    (h : (A.stalk p).Bdry ((A.sectionEval U p u).f n x)) :
    ∃ (T : S.Obj) (t : S.ptOver T p) (f : (S.yon T).Hom U), f p t = u ∧
      (A.sectionCx (S.yon T)).Bdry ((A.res f).f n x) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨T, t, f, z, hu, -, w⟩ := A.spread_primitive u _ x h
  exact ⟨T, t, f, hu, z, w⟩

end CxSh

namespace CxSh.Arrow

variable {S : Site} {T : Site} {A : CxSh S} {B : CxSh T}

lemma augment_appAt (f : A.Arrow B) {p q} (e : f.base q = p) :
    (f.god.appAt e).comp (A.augment.app p) = (B.augment.app q).comp (f.appAt e) := by
  subst p
  exact congr_appAt (q := q) (h := rfl) (h' := rfl) f.augment.symm

lemma eval_onCochains_at (f : A.Arrow B)
    {U : Sh S} {V : Sh T} (a : Piece f.base U V)
    {p q} (e : f.base q = p) (u : U p) (v : V q)
    (h : a.total ⟨q,v⟩ = ⟨p,u⟩) :
    (B.god.sectionEval V q v).comp (f.onCochains a) =
      (f.god.appAt e).comp (A.god.sectionEval U p u) := by
  subst p
  rw [← Piece.sigma_ext h]; rfl

end CxSh.Arrow

namespace SiteTower

variable {I : Type w} [Preorder I] {S : SiteTower.{u,v} I} {i j k l : I}

namespace Sys

variable (A : Sys S)

@[implicit_reducible]
def god : Sys S where
  obj i := (A.obj i).god
  tip := A.tip.god
  step' h := (A.step h).god.hom
  proj' i := (A.proj i).god.hom
  step_refl' i :=
    (congrArg CxSh.Arrow.god (A.step_refl i)).trans CxSh.Arrow.god_id
  step_trans' h e :=
    (congrArg CxSh.Arrow.god (A.step_trans h e)).trans (CxSh.Arrow.god_comp ..)
  step_proj' h :=
    (CxSh.Arrow.god_comp ..).symm.trans (congrArg CxSh.Arrow.god (A.step_proj h))

variable {b n : ℤ}

lemma god_onStalks (hb : A.IsGE b) (h : A.OnStalks) : A.god.OnStalks := by
  intro p
  exact (Cx.IsHColim.transfer_iff (fun i => (A.obj i).augment.app (S.proj i p))
    (A.tip.augment.app p)
    (fun e => (A.step e).augment_appAt (S.step_proj_apply e p))
    (fun i => (A.proj i).augment_appAt (q := p) rfl)
    (fun i => (A.obj i).augment_qiso ⟨_, hb.1 i⟩ _)
    (A.tip.augment_qiso ⟨_, hb.2⟩ _)).mp (h p)

variable {U : Sh (S.obj i)} {V : Sh (S.obj j)}

lemma compare_eval (p : S.tip.pt) (u : U (S.proj i p)) :
    (A.god.stalkProj p i).comp ((A.obj i).god.sectionEval U _ u) =
      (A.tip.god.sectionEval _ p u).comp (A.compare U) := rfl

def errEval (p : S.tip.pt) (u : U (S.proj i p)) :
    A.error U ⟶ₖ fiber (A.god.stalkProj p i) :=
  fiber.map _ _ (A.compare_eval p u)

lemma errEval_fst (p : S.tip.pt) (u : U (S.proj i p)) (x : (A.error U).E n) :
    fiber.fst ((A.errEval p u).f n x) =
    ((A.obj i).god.sectionEval U _ u).f n (fiber.fst x) := rfl

lemma errEval_comm (p : S.tip.pt) (h : i ≤ j) (a : Piece (S.step h) U V)
    (u : U (S.proj i p)) (v : V (S.proj j p)) (e : a.total ⟨_,v⟩ = ⟨_,u⟩) :
    (A.errEval (U := V) p v).comp (A.errMap h a) =
      (fiber.map (f := A.god.stalkProj p i) (g := A.god.stalkProj p j)
        (A.god.stalkStep p h) (.id _) (A.god.stalk_comm p h)).comp
        (A.errEval (U := U) p u) := by
  obtain rfl : tipMap h a p v = u :=
    Piece.sigma_ext (U := U) ((total_tipMap ..).trans e)
  refine Cx.Hom.ext fun m x => fiber.ext ?_ rfl
  exact Cx.Hom.congr_f ((A.step h).eval_onCochains_at a (S.step_proj_apply h p) _ v e)
    (fiber.fst x)

end Sys

/-- Move a point of U over a tip point to a pullback of U. -/
lemma exists_point (h : i ≤ j) {U : Sh (S.obj i)}
    (p : S.tip.pt) (u : U (S.proj i p)) :
    ∃ v : (S.step h).pullSh U (S.proj j p), (⟨_,v⟩ : U.Total) = ⟨_,u⟩ := by
  change ∃ v : U (S.step h (S.proj j p)), _
  rw [S.step_proj_apply]
  exact ⟨u, rfl⟩

namespace Sys

variable {U : Sh (S.obj i)} (A : Sys S) {b n : ℤ}

lemma errEval_dies [IsDirectedOrder I] (hb : A.IsGE b) (hs : A.OnStalks)
    (h : i ≤ j) (x : (A.error ((S.step h).pullSh U)).H n)
    (p : S.tip.pt) (u : U (S.proj i p)) :
    ∃ (k : I) (e : j ≤ k) (v : (S.step (h.trans e)).pullSh U (S.proj k p)),
      (⟨_,v⟩ : U.Total) = ⟨_,u⟩ ∧
      (A.errEval p v).H n ((A.emove U h e).H n x) = 0 := by
  have : Nonempty I := ⟨i⟩
  obtain ⟨z, hz⟩ := exists_point (U := U) h p u
  obtain ⟨k, e, w⟩ := (A.god_onStalks hb hs p).fiberDies
    (A.god.stalkStep_trans p) (A.god.stalk_comm p)
    n j ((A.errEval p z).H n x)
  obtain ⟨v, hv⟩ := exists_point (U := U) (h.trans e) p u
  have m := sigma_ext_move h (S.step_proj_apply e p)
    ((total_move ..).trans (hv.trans hz.symm))
  refine ⟨k, e, v, hv, ?_⟩
  rw [emove, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    errEval_comm _ _ _ (S.move h e U) z v m, Cx.Hom.comp_H]
  exact w

/-- If the error dies at a point (in the fiber of the map on stalks),
spread to a pair of charts. The conclusion is stated as a universal
property: any simultaneous refinement, even on a later site, kills it. -/
lemma spread (p : S.tip.pt) (u : U (S.proj i p))
    (x : (A.error U).H n) (hx : (A.errEval p u).H n x = 0) :
    ∃ (T : (S.obj i).Obj) (W : S.tip.Obj) (w : S.tip.ptOver W p)
      (a : ((S.obj i).yon T).Hom U)
      (b : (S.tip.yon W).Hom ((S.proj i).pullSh ((S.obj i).yon T))),
      a _ (b p w) = u ∧
      ∀ {j : I} (h : i ≤ j) {V : Sh (S.obj j)}
        (c : Piece (S.step h) ((S.obj i).yon T) V)
        (d : ((S.proj j).pullSh V).Hom (S.tip.yon W)),
        b.comp d = tipMap h c →
          (A.errMap h c).H n ((A.errRes a).H n x) = 0 := by
  obtain ⟨x, cyc, rfl⟩ := Cx.cl_surj x
  rw [Cx.Hom.H_cl _ cyc, Cx.cl_eq_zero (cyc.map _), fiber.bdry_left] at hx
  obtain ⟨y, hy, hd⟩ := hx
  rw [errEval_fst] at hy
  obtain ⟨T, t, a, z, rfl, rfl, hz⟩ := (A.obj i).god.spread_primitive u _ _ hy
  let xt := (A.errRes a).f n x
  let r := (A.compare ((S.obj i).yon T)).f (n-1) z - fiber.snd xt
  have hr : (A.tip.god.stalk p).Bdry ((A.tip.god.sectionEval _ p t).f (n-1) r) := by
    rw [show r = _ - _ from rfl, map_sub]
    exact hd
  obtain ⟨W, w, b, hb, e⟩ := A.tip.god.spread_bdry _ r hr
  refine ⟨T, W, w, a, b, congrArg (a _) hb, ?_⟩
  intro j h V c d comm
  rw [Cx.Hom.H_cl _ cyc, Cx.Hom.H_cl _ (cyc.map _),
    Cx.cl_eq_zero ((cyc.map _).map _)]
  refine fiber.bdry_map_left (A.compare_comm h c) xt (y := z) hz ?_
  rw [← comm]
  exact e.map (A.tip.god.res d)

lemma res_emove (h : i ≤ j) (e : j ≤ k)
    {V : Sh (S.obj j)} {W : Sh (S.obj k)}
    (a : Piece (S.step h) U V)
    (b : Piece (S.step (h.trans e)) U W)
    (c : Piece (S.step e) V W)
    (hc : ∀ z, a.total (c.total z) = b.total z) :
    (A.errRes b.hom).comp (A.emove U h e) =
    (A.errMap e c).comp (A.errRes a.hom) := by
  rw [emove, ← errMap_pre, ← errMap_post]
  exact congrArg (A.errMap e) (Piece.ext fun p x =>
    Piece.sigma_ext (U := U) ((total_move ..).trans (hc ⟨p,x⟩).symm))

lemma res_emove_H (h : i ≤ j) (e : j ≤ k)
    {V : Sh (S.obj j)} {W : Sh (S.obj k)}
    (a : Piece (S.step h) U V)
    (b : Piece (S.step (h.trans e)) U W)
    (c : Piece (S.step e) V W)
    (hc : ∀ z, a.total (c.total z) = b.total z) (x) :
    (A.errRes b.hom).H n ((A.emove U h e).H n x) =
    (A.errMap e c).H n ((A.errRes a.hom).H n x) := by
  simpa using Cx.Hom.congr_H (A.res_emove h e a b c hc) x

end Sys

namespace Presentation

variable {B : ∀ i, Sh.{u,0} (S.obj i) → Prop} {U : Sh.{u,0} (S.obj i)}
variable (P : S.Presentation B U) (A : S.Sys) {b n : ℤ}

lemma germ_die (h : i ≤ j) (x : (A.error ((S.step h).pullSh U)).H n)
    (p : S.tip.pt) (v : (S.step h).pullSh U (S.proj j p))
    (hx : (A.errEval p v).H n x = 0) :
    ∃ (k : I) (e : j ≤ k) (s : P.N (h.trans e)) (y : P.V s (S.proj k p)),
      (A.errRes (P.map s).hom).H n ((A.emove U h e).H n x) = 0 ∧
      (P.map s).total ⟨_,y⟩ = ⟨_,v⟩ := by
  obtain ⟨T, W, w, a, b, rfl, die⟩ := A.spread p v x hx
  obtain ⟨k, e, s, c, d, y, ec, ed, rfl⟩ := P.germ h T W (.ofMap a) (.ofMap b) p w
  refine ⟨k, e, s, y, ?_, ?_⟩
  · rw [A.res_emove_H h e _ _ _ ec]
    exact die e c d (Sheets.Hom.ext (funext fun p => funext fun z =>
      Piece.sigma_ext (U := (S.obj j).yon T) ((ed p z).trans (total_tipMap ..).symm)))
  · erw [← ec, ← ed]
    rfl

lemma cover_die [IsDirectedOrder I] (hb : A.IsGE b) (hs : A.OnStalks)
    (h : i ≤ j) (x : (A.error ((S.step h).pullSh U)).H n) :
    ∃ (k : I) (e : j ≤ k) (m : ℕ) (t : Fin m → P.N (h.trans e)),
      (∀ l, (A.errRes (P.map (t l)).hom).H n ((A.emove U h e).H n x) = 0) ∧
      (∀ p z, ∃ l y, (P.map (t l)).app p y = z) := by
  refine (fun hcomp => ?_) (P.compact h
    (fun {k} {_} s => ∃ e : j ≤ k,
      (A.errRes (P.map s).hom).H n ((A.emove U h e).H n x) = 0) ?_ ?_)
  · obtain ⟨k, e, m, t, d, cover⟩ := hcomp
    exact ⟨k, e, m, t, fun l => by obtain ⟨_, q⟩ := d l; exact q, cover⟩
  · rintro k l _ f s t c hc ⟨e, hx⟩
    exact ⟨e.trans f, by
      rw [A.emove_trans U h e f, Cx.Hom.comp_H, AddMonoidHom.comp_apply,
        A.res_emove_H _ _ _ _ _ hc, hx, map_zero]⟩
  · intro p u
    obtain ⟨k, e, v, hv, hx⟩ := A.errEval_dies hb hs h x p u
    obtain ⟨l, f, s, y, hs, hy⟩ := P.germ_die A _ _ p v hx
    exact ⟨l, _, s, y, ⟨e.trans f, by
      rw [A.emove_trans U h e f, Cx.Hom.comp_H]
      exact hs⟩, hy.trans hv⟩

end Presentation
end SiteTower

/-! ## Čech intersections -/

namespace Sh

variable {S : Site} {ι : Type*} (V : ι → Sh S)

def sigmaBasis : Sheets.Basis (fun p => Σ i, V i p) where
  Basic {T} s := ∃ i, ∃ t : S.Fam (V i) T, (V i).sheets.Good t ∧ s = fun p x => ⟨i, t p x⟩
  res f _ h := by
    obtain ⟨i, _, ht, rfl⟩ := h
    exact ⟨i, _, ht.res f, rfl⟩
  exists_basic := by
    rintro p ⟨i, x⟩
    obtain ⟨T, t, _, h, rfl⟩ := (V i).sheets.exists_good x
    exact ⟨T, t, _, ⟨i, _, h, rfl⟩, rfl⟩
  local_eq := by
    rintro T _ _ ⟨i, _, h, rfl⟩ ⟨j, _, k, rfl⟩ p x e
    obtain rfl : i = j := congrArg Sigma.fst e
    obtain ⟨R, y, f, q, he⟩ := (V i).sheets.local_eq h k x (sigma_mk_injective (β := fun i => V i p) e)
    exact ⟨R, y, f, q, fun _ _ => congrArg (Sigma.mk _) (he _ _)⟩

/-- Coproduct model. -/
@[implicit_reducible]
def sigma : Sh S where
  carrier p := Σ i, V i p
  sheets := (sigmaBasis V).generate

namespace sigma

def inj (i : ι) : (V i).Hom (sigma V) where
  app _ x := ⟨i,x⟩
  map _ _ h := (sigmaBasis V).good ⟨i, _, h, rfl⟩

lemma isCoproduct : IsCoproduct (inj V) :=
  fun _ => Function.bijective_id

variable {V} {U : Sh S}

def desc (a : ∀ i, (V i).Hom U) : (sigma V).Hom U where
  app p z := a z.1 p z.2
  map := (sigmaBasis V).map (by
    rintro T _ ⟨i, _, h, rfl⟩
    exact (a i).map h)

lemma desc_inj (a : ∀ i, (V i).Hom U) (i) :
    (desc a).comp (inj V i) = a i := rfl

end sigma
end Sh

namespace SiteTower

variable {I : Type w} [Preorder I] {S : SiteTower.{u,v} I} {i j : I}
variable {B : ∀ i, Sh.{u,0} (S.obj i) → Prop} {U : Sh.{u,0} (S.obj i)}

namespace Presentation

variable (P : S.Presentation B U) {h : i ≤ j}

lemma inter_many (n : ℕ) (t : Fin (n+1) → P.N h) :
    ∃ (r : P.N h) (g : ∀ l, (P.V r).Hom (P.V (t l))),
      (∀ p z l, (P.map (t l)).app p (g l p z) = (P.map r).app p z) ∧
      (∀ p (x : ∀ l, P.V (t l) p),
        (∀ k l, (P.map (t k)).app p (x k) = (P.map (t l)).app p (x l)) →
        ∃! z, ∀ l, g l p z = x l) := by
  induction n with
  | zero =>
    refine ⟨t 0, Fin.cases (Sheets.id _) (fun l => Fin.elim0 l),
      fun p z l => ?_, fun p x _ => ⟨x 0, ?_, ?_⟩⟩
    · obtain rfl : l = 0 := (by omega); rfl
    · intro l; obtain rfl : l = 0 := (by omega); rfl
    · intro z e; exact e 0
  | succ n ih =>
    obtain ⟨s, g, hg, ug⟩ := ih (fun l => t l.succ)
    obtain ⟨r, a, b, ha, hb, u⟩ := P.inter (t 0) s
    refine ⟨r, Fin.cases a (fun l => (g l).comp b), ?_, ?_⟩
    · intro p z l
      cases l using Fin.cases with
      | zero => exact ha ..
      | succ l => exact (hg p (b p z) l).trans (hb p z)
    · intro p x hx
      obtain ⟨y, hy, uy⟩ := ug p (fun l => x l.succ) (fun _ _ => hx _ _)
      obtain ⟨z, ⟨hz, hz'⟩, uz⟩ := u p (x 0) y (by
        rw [← hg p y 0, hy]
        exact hx ..)
      refine ⟨z, ?_, ?_⟩
      · intro l
        cases l using Fin.cases with
        | zero => exact hz
        | succ l =>
          exact (congrArg (g l p) hz').trans (hy l)
      · intro z hz
        refine uz z ⟨hz 0, uy _ (fun l => ?_)⟩
        exact hz l.succ

variable {ι : Type} (t : ι → P.N h)

def sumMap :
    (sigma (fun l => P.V (t l))).Hom ((S.step h).pullSh U) :=
  sigma.desc (fun l => (P.map (t l)).hom)

lemma coproduct_cech (n : ℕ) :
    ∃ (r : (Fin (n+1) → ι) → P.N h)
      (f : ∀ s, (P.V (r s)).Hom (cech (P.sumMap t) n)), IsCoproduct f := by
  choose r g hg ug using fun s => P.inter_many n (t ∘ s)
  let f (s : Fin (n+1) → ι) : (P.V (r s)).Hom (cech (P.sumMap t) n) :=
    cech.lift (P.sumMap t)
      (fun i => (sigma.inj (fun l => P.V (t l)) (s i)).comp (g s i))
      (fun p x i j => (hg s p x i).trans (hg s p x j).symm)
  refine ⟨r, f, ?_⟩
  intro p
  constructor
  · rintro ⟨s, x⟩ ⟨s', y⟩ e
    have he i :
        (⟨s i, g s i p x⟩ : Σ l, P.V (t l) p) = ⟨s' i, g s' i p y⟩ :=
      congrArg (fun z => z.val i) e
    obtain rfl : s = s' := funext fun i => congrArg Sigma.fst (he i)
    exact congrArg (Sigma.mk s)
      ((ug s p (fun i => g s i p y)
        (fun i j => (hg s p y i).trans (hg s p y j).symm)).unique
      (fun i => sigma_mk_injective (β := fun l => P.V (t l) p) (he i))
      (fun _ => rfl))
  · rintro ⟨x, e⟩
    obtain ⟨z, hz, -⟩ := ug (fun i => (x i).1) p (fun i => (x i).2) e
    exact ⟨⟨_,z⟩, Subtype.ext (funext fun i => congrArg (Sigma.mk _) (hz i))⟩

variable [IsDirectedOrder I] (A : S.Sys) {b n : ℤ}

/-- Descend the vanishing along a finite cover. -/
lemma descend [Finite ι]
    (hb : A.IsGE b)
    (ih : ∀ m < n, ∀ V, B j V → A.Dies V m)
    (x : (A.error ((S.step h).pullSh U)).H n)
    (hx : ∀ l, (A.errRes (P.map (t l)).hom).H n x = 0)
    (cover : ∀ p z, ∃ l y, (P.map (t l)).app p y = z) :
    ∃ (k : I) (e : j ≤ k), (A.emove U h e).H n x = 0 := by
  have hsum : (A.errRes (P.sumMap t)).H n x = 0 := by
    refine (A.coproduct (sigma.isCoproduct _)).detect _ (fun l => ?_)
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← A.errRes_comp]
    exact hx l
  have d := A.descent (cech.nerve (P.sumMap t)) hb (cech.isAug _) (fun p =>
    cech.extra _ p (fun z => by
      obtain ⟨l, y, rfl⟩ := cover p z
      exact ⟨⟨l,y⟩, rfl⟩))
    (fun q m hm => by
      obtain ⟨r, _, dec⟩ := P.coproduct_cech t (q+1)
      exact A.dies_coproduct dec (fun s => ih m hm _ (P.mem (r s)))) x (by
        rw [cech.aug, A.errRes_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply, hsum, map_zero])
  obtain ⟨k, e, w⟩ := d
  exact ⟨k, e, by
    rw [Sys.emove, A.errMap_start, Cx.Hom.comp_H, AddMonoidHom.comp_apply, w, map_zero]⟩

include P in
lemma dies
    (hb : A.IsGE b) (hs : A.OnStalks)
    (ih : ∀ m < n, ∀ k V, B k V → A.Dies V m) :
    A.Dies U n := by
  rintro ⟨j, h⟩ x
  obtain ⟨k, e, _, t, d, cov⟩ := P.cover_die A hb hs h x
  obtain ⟨l, f, w⟩ := P.descend t A hb (fun m hm => ih m hm k) _ d cov
  exact ⟨⟨l, le_trans h (e.trans f)⟩, e.trans f, by
    rw [Sys.moving, A.emove_trans U h e f, Cx.Hom.comp_H]
    exact w⟩

end Presentation

theorem WithBasis.dies [IsDirectedOrder I] (h : S.WithBasis B)
    (A : S.Sys) {b : ℤ} (hb : A.IsGE b) (hs : A.OnStalks)
    (n : ℤ) (i : I) (U) (hu : B i U) : A.Dies U n := by
  by_cases hn : n < b
  · refine Cx.HDies.of_subsingleton (fun j => ?_)
    have := hb.error ((S.step j.2).pullSh U) n hn
    infer_instance
  · obtain ⟨P⟩ := h hu
    exact P.dies A hb hs (fun m hm => h.dies A hb hs m)
termination_by (n - b + 1).toNat

theorem Coherent.isContinuous [IsDirectedOrder I] [Nonempty I]
    (h : S.Coherent) : S.IsContinuous := by
  obtain ⟨B, hbasis, terminal⟩ := h
  intro A b hb hs
  refine A.colim_of_dies (fun i n => ?_)
  obtain ⟨U, hu, ht⟩ := terminal i
  exact ⟨U, ht, hbasis.dies A hb hs n i U hu⟩

theorem Continuity.assemblyStep : Continuity where
  continuous h := h.isContinuous

end SiteTower
end OAI.NumberTheory.Transcendence
