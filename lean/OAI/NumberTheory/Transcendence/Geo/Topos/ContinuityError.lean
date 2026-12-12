module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Cech
public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity
public import OAI.NumberTheory.Transcendence.Geo.Cx.TowerDies

/-!
# Proof of continuity, I: setup

On an inverse system of sites (§`SiteTower`), with cone tip, and a system
of cochain complexes of abelian sheaves. To each sheaf of sets U on a
site Sᵢ, associate the fiber, called error, of

    RGamma(U) → RGamma(pᵢ* U),

using derived sections on Sᵢ vs on the tip via pᵢ. We will show that
under `SiteTower.Coherent`, for a basis U, the errors (after pullback
to all subsequent stages) vanish in the colimit (`Sys.Dies`). At U = 1
this gives continuity as stated in `SiteTower.Continuity`.

Here we develop the functoriality of errors, decomposition across
(finite) coproducts of sheaves, the deduction of continuity from
`Dies`, and a Čech descent criterion `Sys.descent`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u v w

open Sh

namespace Sh.Piece

variable {S : Site} {T : Site} {R : Site} {f f' : Geom T S} {g : Geom R T}
variable {U : Sh S} {V : Sh T} {W : Sh R}

def cast (e : f = f') (a : Piece f U V) : Piece f' U V := e ▸ a

lemma total_cast (e : f = f') (a : Piece f U V) : (cast e a).total = a.total :=
  cast_total ..

/-- A piece over a composite induces one from the intermediate pullback. -/
def over (f : Geom T S) (g : Geom R T) {h : Geom R S}
    (e : f.comp g = h) (a : Piece h U W) : Piece g (f.pullSh U) W :=
  let b := a.cast e.symm
  ⟨b.app, by
    change W.sheets.Map (g.pullSheets (f.pullSheets U.sheets)) _
    rw [← Geom.pull_comp]
    exact b.map⟩

lemma total_over {h : Geom R S} (e : f.comp g = h) (a : Piece h U W) (p x) :
    (⟨_, (over f g e a).app p x⟩ : U.Total) = a.total ⟨p,x⟩ := by
  subst h; rfl

lemma sigma_ext {p : S.pt} {x y : U p} (h : (⟨p,x⟩ : U.Total) = ⟨p,y⟩) : x = y :=
  by simpa using h

end Sh.Piece

lemma CxSh.Arrow.onCochains_congr_total {S : Site} {T : Site}
    {A : CxSh S} {B : CxSh T} {f g : A.Arrow B}
    {U : Sh S} {V : Sh T} {a : Piece f.base U V} {b : Piece g.base U V}
    (e : f = g) (h : a.total = b.total) :
    f.onCochains a = g.onCochains b := by
  subst e; rw [Piece.total_injective h]

abbrev Geom.pullShHom {S : Site} {T : Site} (g : Geom T S)
    {U : Sh S} {V : Sh S} (f : U.Hom V) : (g.pullSh U).Hom (g.pullSh V) :=
  g.pullHom f

namespace SiteTower

variable {I : Type w} [Preorder I] {S : SiteTower.{u,v} I} {i j k l : I}
variable {U : Sh (S.obj i)} {V : Sh (S.obj j)} {W : Sh (S.obj k)}

variable (S) in
def move (h : i ≤ j) (e : j ≤ k) (U : Sh (S.obj i)) :
    Piece (S.step e) ((S.step h).pullSh U) ((S.step (h.trans e)).pullSh U) :=
  .over _ _ (S.step_trans h e).symm (.canonical _ _)

lemma total_move (h : i ≤ j) (e : j ≤ k) (U : Sh (S.obj i)) (p x) :
    (⟨_, (S.move h e U).app p x⟩ : U.Total) = ⟨_, x⟩ :=
  Piece.total_over ..

lemma move_comm (h : i ≤ j) (e : j ≤ k)
    {U' : Sh (S.obj i)} (f : U.Hom U') (p x) :
    (S.move h e U').app p (f _ x) = f _ ((S.move h e U).app p x) := by
  refine Piece.sigma_ext (U := U') ((total_move ..).trans ?_)
  exact congrArg (fun z => (⟨_, f z.1 z.2⟩ : U'.Total)) (total_move h e U p x).symm

lemma sigma_ext_move (h : i ≤ j)
    {p q : (S.obj j).pt} (hp : p = q)
    {x : U (S.step h p)} {y : U (S.step h q)}
    (hxy : (⟨_,x⟩ : U.Total) = ⟨_,y⟩) :
    (⟨p,x⟩ : ((S.step h).pullSh U).Total) = ⟨q,y⟩ := by
  subst hp
  rw [Piece.sigma_ext hxy]

lemma total_move_trans (h : i ≤ j) (e : j ≤ k) (d : k ≤ l)
    (U : Sh (S.obj i)) (x) :
    (S.move h e U).total ((S.move (h.trans e) d U).total x) =
      (S.move h (e.trans d) U).total x :=
  sigma_ext_move h (congrArg (fun f => f x.1) (S.step_trans e d).symm)
    ((total_move ..).trans ((total_move ..).trans (total_move ..).symm))

/-- Map between pullbacks to the tip. -/
def tipMap (h : i ≤ j) (a : Piece (S.step h) U V) :
    ((S.proj j).pullSh V).Hom ((S.proj i).pullSh U) :=
  ((a.trans (.canonical (S.proj j) V)).cast (S.step_proj h)).hom

lemma total_tipMap (h : i ≤ j) (a : Piece (S.step h) U V) (p x) :
    (⟨_, tipMap h a p x⟩ : U.Total) = a.total ⟨_,x⟩ :=
  congrFun (Piece.total_cast (S.step_proj h)
    (a.trans (.canonical (S.proj j) V))) ⟨p,x⟩

lemma tipMap_comp (h : i ≤ j) (e : j ≤ k)
    (a : Piece (S.step h) U V) (b : Piece (S.step e) V W)
    (c : Piece (S.step (h.trans e)) U W)
    (hc : ∀ z, a.total (b.total z) = c.total z) :
    (tipMap h a).comp (tipMap e b) = tipMap (h.trans e) c :=
  Sheets.Hom.ext (funext fun p => funext fun _ =>
    Piece.sigma_ext (U := U) ((total_tipMap h a p _).trans <|
      (congrArg a.total (total_tipMap ..)).trans ((hc _).trans (total_tipMap ..).symm)))

lemma tipMap_pre (h : i ≤ j) (a : Piece (S.step h) U V)
    {V' : Sh (S.obj j)} (f : V'.Hom V) :
    tipMap h (a.pre f) = (tipMap h a).comp ((S.proj j).pullShHom f) :=
  Sheets.Hom.ext (funext fun p => funext fun _ =>
    Piece.sigma_ext (U := U) ((total_tipMap ..).trans (total_tipMap h a p _).symm))

lemma tipMap_post (h : i ≤ j) (a : Piece (S.step h) U V)
    {U' : Sh (S.obj i)} (f : U.Hom U') :
    tipMap h (a.post f) = ((S.proj i).pullShHom f).comp (tipMap h a) :=
  Sheets.Hom.ext (funext fun p => funext fun x =>
    Piece.sigma_ext (U := U') ((total_tipMap ..).trans <|
      congrArg (fun z => (⟨_, f z.1 z.2⟩ : U'.Total)) (total_tipMap h a p x).symm))

namespace Sys

variable (A : Sys S)

open Cx (fiber)

private lemma map_congr
    {X : Cx} {Y : Cx} {X' : Cx} {Y' : Cx}
    {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'} {a a' : X ⟶ₖ X'} {b b' : Y ⟶ₖ Y'}
    {h : g.comp a = b.comp f} {h' : g.comp a' = b'.comp f}
    (l : a = a') (r : b = b') :
    fiber.map a b h = fiber.map a' b' h' := by
  subst a b; rfl

def compare (U : Sh (S.obj i)) :=
  (A.proj i).onCochains (.canonical (S.proj i) U)

/-- Difference between derived sections on a stage and on the tip. -/
@[implicit_reducible]
def error (U : Sh (S.obj i)) : Cx := fiber (A.compare U)

lemma compare_comm (h : i ≤ j) (a : Piece (S.step h) U V) :
    (A.compare V).comp ((A.step h).onCochains a) =
      (A.tip.god.res (tipMap h a)).comp (A.compare U) := by
  simp only [compare, ← CxSh.Arrow.onCochains_comp, ← CxSh.Arrow.onCochains_pre]
  exact CxSh.Arrow.onCochains_congr_total (A.step_proj h)
    (funext fun x => (total_tipMap h a x.1 x.2).symm)

def errMap (h : i ≤ j) (a : Piece (S.step h) U V) : A.error U ⟶ₖ A.error V :=
  fiber.map _ _ (A.compare_comm h a)

lemma errMap_comp (h : i ≤ j) (e : j ≤ k)
    (a : Piece (S.step h) U V) (b : Piece (S.step e) V W)
    (c : Piece (S.step (h.trans e)) U W)
    (hc : ∀ z, a.total (b.total z) = c.total z) :
    (A.errMap e b).comp (A.errMap h a) = A.errMap (h.trans e) c := by
  rw [errMap, errMap, fiber.map_comp]
  refine map_congr ?_ ?_
  · rw [← CxSh.Arrow.onCochains_comp]
    exact CxSh.Arrow.onCochains_congr_total (A.step_trans h e).symm (funext hc)
  · rw [← CxSh.res_comp, tipMap_comp h e a b c hc]

variable {U' : Sh (S.obj i)}

lemma compare_res (f : U'.Hom U) :
    (A.compare U').comp ((A.obj i).god.res f) =
      (A.tip.god.res ((S.proj i).pullShHom f)).comp (A.compare U) := by
  rfl

def errRes (f : U'.Hom U) : A.error U ⟶ₖ A.error U' :=
  fiber.map _ _ (A.compare_res f)

lemma errRes_comp {U'' : Sh (S.obj i)} (f : U'.Hom U) (g : U''.Hom U') :
    A.errRes (f.comp g) = (A.errRes g).comp (A.errRes f) := by
  rw [errRes, errRes, errRes, fiber.map_comp]
  rfl

lemma errRes_id :
    A.errRes (U := U) (Sheets.id _) = .id _ :=
  fiber.map_id

lemma errMap_pre (h : i ≤ j) (a : Piece (S.step h) U V)
    {V' : Sh (S.obj j)} (f : V'.Hom V) :
    A.errMap h (a.pre f) = (A.errRes f).comp (A.errMap h a) := by
  rw [errMap, errRes, errMap, fiber.map_comp]
  refine map_congr (CxSh.Arrow.onCochains_pre ..) ?_
  rw [tipMap_pre, CxSh.res_comp]

lemma errMap_post (h : i ≤ j) (a : Piece (S.step h) U V)
    (f : U.Hom U') :
    A.errMap h (a.post f) = (A.errMap h a).comp (A.errRes f) := by
  rw [errMap, errMap, errRes, fiber.map_comp]
  refine map_congr (CxSh.Arrow.onCochains_post ..) ?_
  rw [tipMap_post, CxSh.res_comp]

/-- Push forward an error to a canonical pullback. -/
def start (h : i ≤ j) (U : Sh (S.obj i)) :=
  A.errMap h (.canonical (S.step h) U)

lemma errMap_start (h : i ≤ j) (a : Piece (S.step h) U V) :
    A.errMap h a = (A.errRes a.hom).comp (A.start h U) :=
  A.errMap_pre h (.canonical _ U) a.hom

lemma start_res (h : i ≤ j) (f : U'.Hom U) :
    (A.errRes ((S.step h).pullShHom f)).comp (A.start h U) =
      (A.start h U').comp (A.errRes f) := by
  rw [start, start, ← errMap_pre, ← errMap_post]
  rfl

/-- Transitions on errors of pullbacks. -/
def emove (U : Sh (S.obj i)) (h : i ≤ j) (e : j ≤ k) :=
  A.errMap e (S.move h e U)

lemma emove_trans (U : Sh (S.obj i)) (h : i ≤ j) (e : j ≤ k) (d : k ≤ l) :
    A.emove U h (e.trans d) =
      (A.emove U (h.trans e) d).comp (A.emove U h e) :=
  (A.errMap_comp e d _ _ _ (total_move_trans h e d U)).symm

lemma emove_start (U : Sh (S.obj i)) (h : i ≤ j) (e : j ≤ k) :
    (A.emove U h e).comp (A.start h U) = A.start (h.trans e) U :=
  A.errMap_comp _ _ _ _ _ fun z => total_move h e U z.1 z.2

lemma emove_res (h : i ≤ j) (e : j ≤ k) (f : U'.Hom U) :
    (A.errRes ((S.step (h.trans e)).pullShHom f)).comp (A.emove U h e) =
    (A.emove U' h e).comp (A.errRes ((S.step h).pullShHom f)) := by
  rw [emove, emove, ← errMap_pre, ← errMap_post]
  exact congrArg (A.errMap e) (Piece.ext (move_comm h e f))

def moving (U : Sh (S.obj i)) :
    Cx.Stepping (fun j : Set.Ici i => A.error ((S.step j.2).pullSh U)) :=
  fun j _ => A.emove U j.2

lemma moving_trans (U : Sh (S.obj i)) : (A.moving U).Trans :=
  fun e d => A.emove_trans U _ e d

lemma moving_res (f : U'.Hom U) :
    (A.moving U).Comm (A.moving U') (fun j => A.errRes ((S.step j.2).pullShHom f)) :=
  fun e => A.emove_res _ e f

/-- Vanishing in cohomology colimit of the errors on pullbacks of U. -/
def Dies (U : Sh (S.obj i)) := Cx.HDies (A.moving U)

end Sys
end SiteTower

/-! ## Coproduct decomposition -/

namespace Cx

variable {ι : Type*} {X : Cx} {Y : ι → Cx}

/-- A product of complexes. -/
def IsEProduct (p : ∀ i, X ⟶ₖ Y i) : Prop :=
  ∀ n, Function.Bijective (fun x i => (p i).f n x)

namespace IsEProduct

variable {p : ∀ i, X ⟶ₖ Y i}

lemma qiso (h : IsEProduct p) : (pi.lift p).Qiso :=
  Hom.qiso_of_bijective _ h

lemma bijective_H (h : IsEProduct p) (n : ℤ) :
    Function.Bijective (fun x i => (p i).H n x) := by
  convert (pi.HEquiv Y n).bijective.comp (h.qiso n) using 1
  funext x i
  rw [Function.comp_apply, pi.HEquiv_apply, ← AddMonoidHom.comp_apply,
    ← Hom.comp_H, pi.π_lift]

lemma detect (h : IsEProduct p) {n : ℤ}
    (x : X.H n) (hx : ∀ i, (p i).H n x = 0) : x = 0 :=
  (h.bijective_H n).injective (funext fun i => (hx i).trans (map_zero _).symm)

lemma unit {Y : Cx} {p : X ⟶ₖ Y} (h : IsEProduct (fun _ : Unit => p))
    (n : ℤ) : Function.Bijective (p.f n) :=
  (Equiv.funUnique Unit _).bijective.comp (h n)

lemma fiber {X' : Cx} {Y' : ι → Cx} {q : ∀ i, X' ⟶ₖ Y' i}
    {f : X ⟶ₖ X'} {g : ∀ i, Y i ⟶ₖ Y' i}
    (hp : IsEProduct p) (hq : IsEProduct q)
    (w : ∀ i, (g i).comp (p i) = (q i).comp f) :
    IsEProduct (fun i => fiber.map _ _ (w i)) := by
  intro n
  constructor
  · intro x y e
    exact fiber.ext
      ((hp _).injective (funext fun i => congrArg fiber.fst (congrFun e i)))
      ((hq _).injective (funext fun i => congrArg fiber.snd (congrFun e i)))
  · intro x
    obtain ⟨a, ha⟩ := (hp n).surjective (fun i => fiber.fst (x i))
    obtain ⟨b, hb⟩ := (hq _).surjective (fun i => fiber.snd (x i))
    exact ⟨fiber.mk a b, funext fun i => fiber.ext (congrFun ha i) (congrFun hb i)⟩

end IsEProduct
end Cx

namespace Sh

variable {S : Site} {ι : Type*} {U : Sh S} {V : ι → Sh S}

/-- A coproduct of sheaves. -/
def IsCoproduct (f : ∀ i, (V i).Hom U) : Prop :=
  ∀ p, Function.Bijective (fun z : (Σ i, V i p) => f z.1 p z.2)

namespace IsCoproduct

variable {f : ∀ i, (V i).Hom U}

lemma pull {T : Site} (h : IsCoproduct f) (g : Geom T S) :
    IsCoproduct (fun i => g.pullShHom (f i)) :=
  fun p => h (g p)

lemma cochains (h : IsCoproduct f) (A : CxSh S) :
    Cx.IsEProduct (fun i => A.god.res (f i)) := by
  intro n
  constructor
  · intro x y e
    refine A.dataEval_ext ?_
    intro p a
    obtain ⟨⟨i,b⟩, rfl⟩ := (h p).surjective a
    exact congrArg (A.dataEval (V i) p b n) (congrFun e i)
  · intro x
    let d p (z : Σ i, V i p) := A.dataEval _ p z.2 n (x z.1)
    let eqv p := Equiv.ofBijective _ (h p)
    obtain ⟨y, e⟩ := (A.dataEval_bijective _ n).surjective (fun p a => d p ((eqv p).symm a))
    refine ⟨y, funext fun i => A.dataEval_ext fun p b => ?_⟩
    exact (congrFun (congrFun e p) (eqv p ⟨i,b⟩)).trans
      (congrArg (d p) ((eqv p).symm_apply_apply _))

lemma unit {W : Sh S} {g : W.Hom U} (h : ∀ p, Function.Bijective (g p)) :
    IsCoproduct (fun _ : Unit => g) :=
  fun p => (h p).comp
    (Function.bijective_iff_has_inverse.mpr
      ⟨fun x => ⟨(),x⟩, fun _ => rfl, fun _ => rfl⟩ :
      Function.Bijective (fun z : (Σ _ : Unit, W p) => z.2))

end IsCoproduct

def oneHom (U : Sh S) : U.Hom (Sh.const S Unit) where
  app _ _ := ()
  map _ _ _ := Sheets.global_const S () _

end Sh

namespace CxSh

variable {S : Site} {U : Sh S}

lemma qiso_god_res (A : CxSh S) {V : Sh S} (g : V.Hom U)
    (h : ∀ p, Function.Bijective (g p)) :
    (A.god.res g).Qiso :=
  Cx.Hom.qiso_of_bijective _ ((IsCoproduct.unit h).cochains A).unit

lemma qiso_oneHom (A : CxSh S) (h : ∀ p, Nonempty (Unique (U p))) :
    (A.god.res U.oneHom).Qiso :=
  A.qiso_god_res _ fun p => by
    let := (h p).some
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨default, rfl⟩⟩

end CxSh

namespace SiteTower.Sys

variable {I : Type w} [Preorder I] {S : SiteTower.{u,v} I} {i j : I}
variable {U : Sh (S.obj i)} (A : Sys S)

open Cx (fiber)

section

variable {ι : Type*} {V : ι → Sh (S.obj i)} {f : ∀ i, (V i).Hom U}

lemma coproduct (h : IsCoproduct f) :
    Cx.IsEProduct (fun i => A.errRes (f i)) :=
  (h.cochains _).fiber ((h.pull _).cochains _) (fun i => A.compare_res (f i))

lemma dies_coproduct [IsDirectedOrder I] [Finite ι] (h : IsCoproduct f)
    {n : ℤ} (d : ∀ i, A.Dies (V i) n) : A.Dies U n :=
  haveI : IsDirectedOrder (Set.Ici i) := DirectedOn.isDirectedOrder (fun x hx y _ => by
    obtain ⟨z, h, d⟩ := exists_ge_ge x y
    exact ⟨z, le_trans hx h, h, d⟩)
  Cx.HDies.of_jointly_detect (fun i => A.moving (V i)) (fun _ => A.moving_trans _)
    _ (fun i => A.moving_res (f i)) (fun _ => (A.coproduct (h.pull _)).detect) d

end

/-! ## Continuity at the terminal sheaf -/

lemma rg_comm (h : i ≤ j) : (A.proj j).rg.comp (A.step h).rg = (A.proj i).rg := by
  rw [← CxSh.Arrow.rg_comp, step_proj]

def globalToError (U : Sh (S.obj i)) : fiber (A.proj i).rg ⟶ₖ A.error U :=
  fiber.map ((A.obj i).god.res U.oneHom) (A.tip.god.res ((S.proj i).pullSh U).oneHom) rfl

lemma globalToError_qiso (h : ∀ p, Nonempty (Unique (U p))) :
    (A.globalToError U).Qiso :=
  fiber.qiso_map _ ((A.obj i).qiso_oneHom h) (A.tip.qiso_oneHom (fun _ => h _))

lemma globalToError_comm (h : i ≤ j) {V : Sh (S.obj j)} (a : Piece (S.step h) U V) :
    (A.errMap h a).comp (A.globalToError U) =
    (A.globalToError V).comp (fiber.map (f := (A.proj i).rg) (A.step h).rg (.id _) (A.rg_comm h)) := by
  erw [globalToError, globalToError, errMap, fiber.map_comp]

lemma Dies.start {A : Sys S} {n : ℤ} (d : A.Dies U n)
    (x : (A.error U).H n) :
    ∃ (j : I) (h : i ≤ j), (A.start h U).H n x = 0 := by
  obtain ⟨j, h, e⟩ := d ⟨i, le_rfl⟩ ((A.start le_rfl U).H n x)
  exact ⟨j, j.2, by
    rw [← emove_start A U (le_refl i) j.2, Cx.Hom.comp_H]
    exact e⟩

lemma colim_of_dies [IsDirectedOrder I] [Nonempty I]
    (h : ∀ i n, ∃ U : Sh (S.obj i), (∀ p, Nonempty (Unique (U p))) ∧ A.Dies U n) :
    Cx.IsHColim (fun _ _ h => (A.step h).rg) (fun i => (A.proj i).rg) := by
  refine (Cx.IsHColim.iff_fiberDies ?_ ?_ A.rg_comm).mpr ?_
  · intro i; rw [step_refl, CxSh.Arrow.rg_id]
  · intro i j k h e; rw [← CxSh.Arrow.rg_comp, ← step_trans]
  · intro n i x
    obtain ⟨U, hu, d⟩ := h i n
    obtain ⟨j, e, hj⟩ := d.start ((A.globalToError U).H n x)
    refine ⟨j, e, (A.globalToError_qiso (U := (S.step e).pullSh U)
      (fun _ => hu _) n).injective ?_⟩
    rw [map_zero, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
      ← A.globalToError_comm e (.canonical _ U), Cx.Hom.comp_H]
    exact hj

/-! ## Čech descent -/

variable {X : ℕ → Sh (S.obj i)} (F : Semi X)

def compareSemi : (F.cochains (A.obj i)).Hom ((F.pull (S.proj i)).cochains A.tip) :=
  (Semi.Piece.canonical F (S.proj i)).cochains (A.proj i)

def tower : Cx.Tower (fun m => A.error (X m)) :=
  (A.compareSemi F).tower.fiber


variable {b : ℤ} {a : (X 0).Hom U}

lemma tower_aug (ha : F.IsAug a) :
    ((A.tower F).d 0).comp (A.errRes a) = 0 :=
  Cx.Tower.Hom.fiber_d_zero_comp (f := (A.compareSemi F).tower)
    _ _ (ha.cochains (A.obj i)).w ((ha.pull _).cochains _).w (A.compare_res a)

lemma tower_aug_qiso (hb : A.IsGE b) (ha : F.IsAug a)
    (hex : ∀ p, Nonempty (F.Extra a p)) :
    ((A.tower F).aug _ (A.tower_aug F ha)).Qiso :=
  Cx.Tower.Hom.qiso_augFiber (f := (A.compareSemi F).tower)
    _ _ (ha.cochains (A.obj i)).w ((ha.pull _).cochains _).w (A.compare_res a)
    (F.qiso_aug_of_extra _ ha ⟨_, hb.1 i⟩ hex)
    ((F.pull _).qiso_aug_of_extra _ (ha.pull _) ⟨_, hb.2⟩
      (fun _ => ⟨Semi.Extra.pull _ _ (hex _).some⟩))

lemma IsGE.error {A : Sys S} (hb : A.IsGE b) (U : Sh (S.obj i)) :
    (A.error U).IsGE b :=
  fun n hn => fiber.isGE ((hb.1 i).cochains _) (hb.2.cochains _) n (by omega)

section

variable {Y : ℕ → Sh (S.obj j)} {G : Semi Y}

def towerRight (h : i ≤ j) (k : F.Piece G (S.step h)) :
    ((F.pull (S.proj i)).cochains A.tip).Hom ((G.pull (S.proj j)).cochains A.tip) where
  app n := A.tip.god.res (tipMap h (k.app n))
  comm {n} m := by
    have w : (k.app n).pre (G.face m) = (k.app (n+1)).post (F.face m) :=
      Piece.ext (k.comm m)
    have e := congrArg (tipMap h) w
    rw [tipMap_pre, tipMap_post] at e
    exact congrArg A.tip.god.res e

def towerMap (h : i ≤ j) (k : F.Piece G (S.step h)) :
    (A.tower F).Hom (A.tower G) :=
  Cx.Tower.Hom.fiberMap (l := (k.cochains (A.step h)).tower)
    (r := (A.towerRight F h k).tower)
    (t := (A.compareSemi F).tower) (b := (A.compareSemi G).tower)
    (Cx.Tower.Hom.ext (fun n => A.compare_comm h (k.app n)))

end

def towerMoving ⦃j k : Set.Ici i⦄ (e : j ≤ k) :
    (A.tower (F.pull (S.step j.2))).Hom (A.tower (F.pull (S.step k.2))) :=
  A.towerMap _ e
    { app := fun n => S.move j.2 e (X n)
      comm := fun m => move_comm _ _ (F.face m) }

lemma towerMoving_trans {j k l : Set.Ici i} (e : j ≤ k) (d : k ≤ l) :
    A.towerMoving F (e.trans d) = (A.towerMoving F d).comp (A.towerMoving F e) :=
  Cx.Tower.Hom.ext (fun n => A.moving_trans (X n) e d)

open scoped Cx.Tower

lemma descent_aux (hb : A.IsGE b) (ha : F.IsAug a)
    (hex : ∀ p, Nonempty (F.Extra a p))
    {n : ℤ} (die : ∀ p, ∀ m < n, A.Dies (X (p+1)) m)
    {j : Set.Ici i} (x : (A.error ((S.step j.2).pullSh U)).H n)
    (hx : (A.errRes ((S.step j.2).pullShHom a)).H n x = 0) :
    ∃ (k : Set.Ici i) (h : j ≤ k), (A.moving U h).H n x = 0 :=
  Cx.Tower.aug_dies (A.towerMoving F) (A.towerMoving_trans F)
    (.of_isGE (fun _ _ => hb.error _))
    (fun p => die p _ (by vomega))
    (A.moving U) _
    (fun _ => A.tower_aug _ (ha.pull _))
    (A.moving_res a)
    (fun _ => A.tower_aug_qiso _ hb (ha.pull _)
      (fun _ => ⟨Semi.Extra.pull _ _ (hex _).some⟩)) hx

/-- Descent for an error class. If it dies on the cover, and lower
degree errors on subsequent terms of the Čech nerve die in the
colimit, then the class dies in the colimit. -/
lemma descent (hb : A.IsGE b) (ha : F.IsAug a)
    (hex : ∀ p, Nonempty (F.Extra a p))
    {n : ℤ} (die : ∀ p, ∀ m < n, A.Dies (X (p+1)) m)
    (x : (A.error U).H n)
    (hx : (A.errRes a).H n x = 0) :
    ∃ (j : I) (h : i ≤ j), (A.start h U).H n x = 0 := by
  have d := A.descent_aux F hb ha hex die (j := ⟨i, le_rfl⟩)
    ((A.start le_rfl U).H n x)
  erw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, start_res,
    Cx.Hom.comp_H, AddMonoidHom.comp_apply, hx, map_zero] at d
  obtain ⟨j, h, e⟩ := d rfl
  exact ⟨j, j.2, by
    rw [← emove_start A U (le_refl i) j.2, Cx.Hom.comp_H]
    exact e⟩

end SiteTower.Sys
end OAI.NumberTheory.Transcendence
