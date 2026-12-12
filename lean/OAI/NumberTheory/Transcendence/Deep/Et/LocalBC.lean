module

public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.Continuity
public import OAI.NumberTheory.Transcendence.Geo.Topos.PushFiber
import OAI.NumberTheory.Transcendence.Deep.Et.LocTower
import OAI.NumberTheory.Transcendence.Deep.Et.Slice
import OAI.NumberTheory.Transcendence.Geo.Limit.Base
import OAI.NumberTheory.Transcendence.Geo.Topos.FiberPresentation
import OAI.NumberTheory.Transcendence.Geo.Topos.PushBCSingle

/-!
# Strict localization BC

Using continuity, qcqs pushforward is computed on strict
localizations. Hence base change along any morphism inducing
isomorphisms on strict localizations; also continuity of pushforward
in the coefficients.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Spread OverPoint
open Site (Gen)
open EtSite (map cart)
open Geom (constPt)

attribute [local implicit_reducible] WithTop.recTopCoe Geom.comp

universe u v
variable {X Y Z : Scheme.{0}}

@[expose] public section

lemma Site.Gen.up_liftLoc_cast {y p q : Y.GeomPt} (g : (EtSite Y).Gen y p) (e : p = q) :
    (g.cast rfl e).liftLoc.up = g.liftLoc.up := by cases e; rfl

lemma Site.Gen.up_liftLoc_push {y p : Y.GeomPt} (g : (EtSite Y).Gen y p) (f : Y ⟶ X) :
    (g.push (EtSite.map f)).liftLoc.up = g.liftLoc.up.push (y.mapLoc f) :=
  congrArg (OverPoint.mk _) (g.push_liftLoc f)

namespace EtSite

variable {f : X ⟶ Y} {y : Y.GeomPt} {j : Z ⟶ X} {g : Z ⟶ y.loc}

/-- Canonical generization to points of the strict localization. -/
def locTrans (y : Y.GeomPt) :
    (constPt (EtSite y.loc) y).Trans (map y.locMap) where
  app p := Gen.ofLift (p.taut _)
  good _ := Sheets.map_from_const (fun t => OverSite.triangle_global t.span t.span_fac)

/-- Pulled to any Z over the strict localization. -/
def fiberTrans (sq : CommSq j g f y.locMap) :
    (constPt (EtSite Z) y).Trans ((map f).comp (map j)) :=
  ((locTrans y).prePt (map g)).cast rfl (square sq)

lemma fiberTrans_up (sq : CommSq j g f y.locMap) (p : Z.GeomPt) :
    ((fiberTrans sq).app p).liftLoc.up = p.push g := by
  rw [fiberTrans, Geom.Trans.cast_app, Site.Gen.up_liftLoc_cast]
  change (Gen.ofLift ((p.push g).taut y.locMap)).liftLoc.up = _
  rw [Gen.liftLoc_ofLift, Lift.up_taut]

end EtSite

end

namespace EtLocalBC

variable {f : X ⟶ Y} {y : Y.GeomPt} {j : Z ⟶ X} {g : Z ⟶ y.loc}
    (sq : IsPullback j g f y.locMap)

structure Stage.obj (f : X ⟶ Y) (y : Y.GeomPt) (i : WithTop y.Idx) where
  dom : Scheme.{0}
  fst : dom ⟶ X
  snd : dom ⟶ y.locTower.obj i
  pb : IsPullback fst snd f (y.locProj i)

@[implicit_reducible] def ob : (i : WithTop y.Idx) → Stage.obj f y i :=
  WithTop.recTopCoe ⟨Z,j,g,sq⟩ (fun _ => ⟨_,_,_,.of_hasPullback _ _⟩)

lemma nat (y : Y.GeomPt) :
    y.locTower.Natural (Tower.const _ Y) y.locProj :=
  fun _ _ h => (y.locProj_nat h).trans (Category.comp_id _).symm

@[implicit_reducible] def base : Tower (WithTop y.Idx) :=
  Tower.ofPullback (Tower.cartesian_const f).natural (nat y) (fun i => (ob sq i).pb)

lemma cartesian :
    (base sq).Cartesian y.locTower (fun i => (ob sq i).snd) :=
  (Tower.cartesian_const f).ofPullback ..

instance [QuasiCompact f] [QuasiSeparated f] : (base sq).Good :=
  (cartesian sq).good_of_qcqs
    (fun i => MorphismProperty.of_isPullback (P := @QuasiCompact) (ob sq i).pb inferInstance)
    (fun i => MorphismProperty.of_isPullback (P := @QuasiSeparated) (ob sq i).pb inferInstance)

lemma step {i j} (e : i ≤ j) :
    (base sq).map e ≫ (ob sq i).fst = (ob sq j).fst :=
  (Tower.ofPullback_fst (Tower.cartesian_const f).natural (nat y)
    (fun i => (ob sq i).pb) e).trans (Category.comp_id _)

abbrev piece (i : y.LocStage) :=
  OverSite.pullPiece EtField.sp (y.locChart i) (ob sq i).pb.toCommSq

lemma slice (i : y.LocStage) : (piece sq i).IsSlice :=
  OverSite.isSlice_pullPiece EtField.sp (y.locChart i) (ob sq i).pb

abbrev based : (base sq).et.Based (map j) where
  base i := map (ob sq i).fst
  step e := (EtSite.map_comp ..).symm.trans (congrArg map (step sq e))
  proj _ := (EtSite.map_comp ..).symm.trans (congrArg map (step sq le_top))

-- Total points of the pulled neighborhood can be recognized by
-- their base point and their image point in the neighborhood.
lemma total_ext (U : Y.EtChart) {p q : ((map f).overSh U).Total}
    (h : p.1 = q.1) (e : p.2.up = q.2.up) :
    p = q := by
  obtain ⟨p,s⟩ := p
  obtain ⟨q,t⟩ := q
  obtain rfl : p = q := h
  exact congrArg (Sigma.mk _) (Lift.up_injective e)

lemma locLift_up {x : Y.GeomPt} (h : (EtSite Y).Gen y x) (i : y.LocStage) :
    (h.on (U := y.locChart i) (y.locLiftAt i)).up =
      h.liftLoc.up.push (y.locTower.map le_top) := by
  rw [← y.span_locLiftAt i]
  exact congrArg (OverPoint.mk _) (h.hom_on _)

@[implicit_reducible] def presentation :
    (base sq).et.FiberPresentation (map f) y (map j)
      (EtSite.fiberTrans sq.toCommSq) where
  toBased := based sq
  U := y.locChart
  t i := y.locLiftAt i
  cover _ x := y.locChart_factor x
  piece := piece sq
  compat_proj i p := by
    apply total_ext
    · exact congrArg (fun k : Geom _ _ => k.pt p) ((based sq).proj i)
    · change (p.push _).push (ob sq i).snd =
        (((EtSite.fiberTrans sq.toCommSq).app p).on (U := y.locChart i) _).up
      refine Eq.trans ?_ (locLift_up ((EtSite.fiberTrans sq.toCommSq).app p) i).symm
      rw [EtSite.fiberTrans_up, ← push_comp, ← push_comp, (cartesian sq).w]
      rfl
  compat_step {i k} e := by
    refine ⟨y.locChartMap e, Lift.ext (y.locLiftAt_map e), fun p => ?_⟩
    apply total_ext
    · exact congrArg (fun h : Geom _ _ => h.pt p) ((based sq).step e)
    · change (p.push _).push (ob sq i).snd =
        (p.push (ob sq k).snd).push (y.locTower.map e)
      rw [← push_comp, ← push_comp, (cartesian sq).w]

attribute [local irreducible] CxSh.Arrow.RpushFiber CxSh.god Geom.pushCx CxSh.sectionCx

set_option backward.isDefEq.respectTransparency false in
include sq in
public lemma fiber_qiso [EtCoherence] [SiteTower.Continuity.{1,1,0,u,v}]
    [QuasiCompact f] [QuasiSeparated f]
    {A : CxSh.{_,u} (EtSite X)} {B : CxSh.{_,v} (EtSite Z)}
    (u : A.Arrow B) (e : u.base = map j)
    (τ : (constPt (EtSite Z) y).Trans ((map f).comp u.base))
    (ht : ∀ p : Z.GeomPt,
      (Site.Gen.liftLoc (x := y)
        (Geom.Trans.app (f := Geom.constPt (Y := EtSite Y) (EtSite Z) y)
          (f' := (map f).comp u.base) τ p)).up = p.push g)
    (ha : A.BoundedBelow) (hb : B.BoundedBelow) (hu : u.Qiso) :
    (u.RpushFiber (map f) y τ).Qiso := by
  refine (presentation sq).RpushFiber_qiso_of_base (σ := τ) u
    (base sq).continuous_et ha hb hu ?_ e ?_
  · intro i
    apply Cx.Hom.qiso_of_bijective
    unfold SiteTower.FiberPresentation.compare
    apply CxSh.Arrow.IsPull.onCochains_of_slice (Geom.isPull_pullCxArrow _ A)
    exact slice sq i
  · refine Geom.Trans.ext fun p => Gen.liftLoc_injective (Lift.up_injective ?_)
    rw [Geom.Trans.cast_app, Site.Gen.up_liftLoc_cast, ht, EtSite.fiberTrans_up]

variable [EtCoherence] [SiteTower.Continuity.{1,1,0,u,u}]

include sq in
lemma atAux {X₀ Y₀ : Scheme.{0}} {b : X ⟶ X₀} {i : Y ⟶ Y₀} {f₀ : X₀ ⟶ Y₀}
    [QuasiCompact f₀] [QuasiSeparated f₀]
    (s : IsPullback b f f₀ i) (iso : IsIso (y.mapLoc i))
    {A : CxSh.{_,u} (EtSite X₀)} (ha : A.BoundedBelow) :
    ((Geom.bcArrow (cart s) A).app y).Qiso := by
  have sq' : IsPullback (j ≫ b) (g ≫ y.mapLoc i) f₀ (y.push i).locMap := by
    apply (sq.paste_horiz s).of_iso (.refl _) (.refl _) (asIso (y.mapLoc i)) (.refl _) <;> simp
  have : QuasiCompact f :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) s inferInstance
  have : QuasiSeparated f :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) s inferInstance
  let B := (map b).pullCx A
  let v : A.Arrow B := (map b).pullCxArrow A
  let D := (map j).pullCx B
  let u : B.Arrow D := (map j).pullCxArrow B
  have hb : B.BoundedBelow := ha.imp fun _ h p => h _
  have hd : D.BoundedBelow := hb.imp fun _ h p => h _
  let τ : (constPt (EtSite Z) y).Trans ((map f).comp u.base) :=
    EtSite.fiberTrans sq.toCommSq
  change ((v.Rpush _ _ _ (cart s)).app y).Qiso
  apply (fiber_qiso sq u rfl τ (EtSite.fiberTrans_up sq.toCommSq)
    hb hd (fun _ => Cx.Hom.qiso_id)).cancel_left
  rw [u.RpushFiber_Rpush v _ _ _ (cart s) y τ _ rfl]
  apply fiber_qiso sq' (u.comp v) (EtSite.map_comp j b).symm _ _ ha hd
    (fun _ => Cx.Hom.qiso_id)
  intro p
  rw [Geom.Trans.cast_app, Site.Gen.up_liftLoc_cast]
  exact (Site.Gen.up_liftLoc_push (τ.app p) i).trans
    ((congrArg (OverPoint.push · (y.mapLoc i)) (EtSite.fiberTrans_up sq.toCommSq p)).trans
      (p.push_comp g (y.mapLoc i)).symm)

section

variable {X₀ Y₀ : Scheme.{0}} {b : X ⟶ X₀} {i : Y ⟶ Y₀} {f₀ : X₀ ⟶ Y₀}
    [QuasiCompact f₀] [QuasiSeparated f₀]

public lemma at_of_iso
    (s : IsPullback b f f₀ i) (iso : IsIso (y.mapLoc i))
    {A : CxSh.{_,u} (EtSite X₀)} (ha : A.BoundedBelow) :
    ((Geom.bcArrow (cart s) A).app y).Qiso :=
  atAux (IsPullback.of_hasPullback f y.locMap) s iso ha

public lemma push_at_of_iso
    (s : IsPullback b f f₀ i) (iso : IsIso (y.mapLoc i))
    (A : CxSh.{_,u} (EtSite X₀)) (n) :
    Function.Bijective (((Geom.pushBcArrow (cart s) A).app y).f n) :=
  Geom.PushBaseChange.of_bc_term _ _
    (at_of_iso s iso ⟨_, AbSh.single.isGE _ _⟩ n)

end

public theorem assemblyStep : EtLocalBC.{u} where
  etale sq := EtSite.isPull_bc_etale sq
  push_etale sq := EtSite.push_bc_etale sq
  bc sq _ ha _ := at_of_iso sq inferInstance ha
  push_bc sq A _ := push_at_of_iso sq inferInstance A

end EtLocalBC

namespace EtRpushContinuous

variable [EtLocalBC.{u}] [SiteTower.Continuity.{1,1,v,u,u}]
    {f : X ⟶ Y} [QuasiCompact f] [QuasiSeparated f]
    {I : Type v} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {A : I → CxSh.{_,u} (EtSite X)} {F : CxSh.{_,u} (EtSite X)}
    (s : ∀ ⦃i j⦄, i ≤ j → (A i).Hom (A j)) (t : ∀ i, (A i).Hom F)
    (refl : ∀ i, s (le_refl i) = .id _)
    (trans : ∀ {i j k} (h : i ≤ j) (e : j ≤ k), s (h.trans e) = (s e).comp (s h))
    (comm : ∀ {i j} (h : i ≤ j), (t j).comp (s h) = t i)
    (d : ℤ) (bdA : ∀ i, (A i).IsGE d) (bdF : F.IsGE d)
    (stalk : ∀ p, Cx.IsHColim (fun _ _ h => (s h).app p) (fun i => (t i).app p))

attribute [local irreducible] CxSh.god CxSh.sectionCx Geom.pushCx CxSh.Hom.Rpush

include refl trans comm bdA bdF stalk

lemma aux (y : Y.GeomPt) {b : Z ⟶ X} {g : Z ⟶ y.loc} (sq : IsPullback b g f y.locMap) :
    Cx.IsHColim (fun _ _ h => ((s h).Rpush (map f)).app y)
      (fun i => ((t i).Rpush (map f)).app y) := by
  have : QuasiCompact g := MorphismProperty.of_isPullback (P := @QuasiCompact) sq inferInstance
  have : QuasiSeparated g :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) sq inferInstance
  have : CompactSpace Z := (quasiCompact_iff_compactSpace g).mp inferInstance
  have : QuasiSeparatedSpace Z := (quasiSeparated_iff_quasiSeparatedSpace g).mp inferInstance
  have h := EtSite.cohCompactSite Z (fun _ _ e => (map b).pullCxHom (s e))
    (fun i => (map b).pullCxHom (t i))
    (fun i => by rw [refl]; rfl)
    (fun h e => by rw [trans]; rfl)
    (fun h => by rw [← comm h]; rfl) d (fun i p => bdA i _) (fun p => bdF _) (fun p => stalk _)
  let q := y.locPt
  have center := y.strict_loc.etCenter
  have k : Cx.IsHColim (fun _ _ e => (((map b).pullCxHom (s e)).Rpush (map g)).app q)
      (fun i => (((map b).pullCxHom (t i)).Rpush (map g)).app q) :=
    (Cx.IsHColim.transfer_iff (fun i => (map g).toStalk _ q) ((map g).toStalk _ q)
      (fun e => CxSh.Hom.toStalk _ _ _) (fun i => CxSh.Hom.toStalk _ _ _)
      (fun _ => Geom.toStalk_qiso _ _ center) (Geom.toStalk_qiso _ _ center)).mp h
  rw [← show (map y.locMap) q = y from y.push_locPt]
  refine (Cx.IsHColim.transfer_iff
    (fun i => (Geom.bcArrow (cart sq) (A i)).app q)
    ((Geom.bcArrow (cart sq) F).app q) ?_ ?_
    (fun i => EtLocalBC.bc sq ⟨d, bdA i⟩ q)
    (EtLocalBC.bc sq ⟨d, bdF⟩ q)).mpr k
  · exact fun e => eq_of_heq (CxSh.Arrow.congr_heq_app
      (Geom.bcArrow_naturality (cart sq) (s e)) q)
  · exact fun i => eq_of_heq (CxSh.Arrow.congr_heq_app
      (Geom.bcArrow_naturality (cart sq) (t i)) q)

end EtRpushContinuous

public theorem EtRpushContinuous.assemblyStep
    [EtLocalBC.{u}] [SiteTower.Continuity.{1,1,v,u,u}] :
    EtRpushContinuous.{u,v} where
  cont := by
    intro X Y f _ _ I _ _ _ A F s t r c e d a b stk y
    exact EtRpushContinuous.aux s t r c e d a b stk y (.of_hasPullback f y.locMap)

end OAI.NumberTheory.Transcendence
