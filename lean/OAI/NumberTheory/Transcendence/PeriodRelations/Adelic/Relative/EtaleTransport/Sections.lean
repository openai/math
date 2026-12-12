module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.Curve
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.HigherImages
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.LocalSystems

/-!
# Sections near the edge

A class in the stalk of a higher direct image comes from
a class on the total space over an étale neighbourhood —
here just in the sense of compatibility on fibers, via the
canonical map to the cohomology of the fiber. This is all
that is needed to transport paths.

Also record general compatibilities of the edge map.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport

open AlgebraicGeometry CategoryTheory
open CxSh Arch Cell Function

attribute [local irreducible] CxSh.god Geom.pushCx

lemma germ_of_cycle {X : Site} (B : CxSh X) (i)
    (s : ∀ x, ((B.cycles i).stalk x))
    (hs : (B.cycles i).sheets.Global s) :
    ∃ v : B.globalCx.H i, ∀ x, (B.globalEval x).H i v = (B.cyclesCl i).app x (s x) := by
  have h : (B.sheets i).Global (fun x => (B.cyclesVal i).app x (s x)) :=
    fun U => (B.cyclesVal i).map (hs U)
  let t : B.globalCx.E i := ⟨fun x _ => (B.cyclesVal i).app x (s x),fun U _ _ => h U⟩
  have hc : B.globalCx.Cycle t := by
    rw [Cx.cycle_iff rfl]
    exact Sheets.Hom.ext (funext fun x => funext fun _ =>
      (Cx.cycle_iff rfl _).mp (B.cycle_cyclesVal i x (s x)))
  exact ⟨_,fun x => ((B.globalEval x).H_cl hc).trans (B.cyclesCl_apply ..).symm⟩

attribute [local irreducible] CxSh.sectionCx

lemma toStalk_of_cycle {Y Z X : Site}
    {B : CxSh Y} {A : CxSh Z} {g : Geom Z X}
    (u : B.Arrow (g.Rpush A)) (i)
    (s : ∀ x, (B.cycles i).stalk (u.base x))
    (hs : (u.base.pullSheets (B.cycles i).sheets).Global s) :
    ∃ v : A.Rsections.H i, ∀ x,
      (g.toStalk A x).H i v = (u.app x).H i ((B.cyclesCl i).app _ (s x)) := by
  obtain ⟨v,hv⟩ := germ_of_cycle (g.Rpush A) i (fun x => (u.cycles i).app x (s x))
    (fun V => (u.cycles i).map (hs V))
  refine ⟨(g.pushGlobalCx A.god).H i v, fun x => ?_⟩
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, Geom.toStalk, Geom.pushToStalk,
    Cx.Hom.comp_assoc, Geom.globalToPush_push, Cx.Hom.comp_id]
  exact (hv x).trans (u.H_cyclesCl i x (s x)).symm

variable {S T V : Scheme.{0}} {X : SFT S} {Y : SFT T} {Z : SFT V}
  {f : T ⟶ S} {g : V ⟶ T}

abbrev move (m : ℕ) (c : SFT.Cart f Y X) : (derived X m).Arrow (derived Y m) :=
  bc m (EtSite.cart c.pb)

lemma lift_cart (c : SFT.Cart f Y X)
    {w} (e : g ≫ f = w) (k : SFT.Cart w Z X) :
    ∃ d : SFT.Cart g Z Y, d.hom ≫ c.hom = k.hom := by
  subst w
  have h : k.hom ≫ X.π = (Z.π ≫ g) ≫ f := by simp
  refine ⟨⟨c.pb.lift _ _ h, ?_⟩, c.pb.lift_fst _ _ h⟩
  exact IsPullback.of_right (by rw [c.pb.lift_fst]; exact k.pb)
    (c.pb.lift_snd _ _ h) c.pb

lemma move_comp (m : ℕ) (c : SFT.Cart f Y X) (d : SFT.Cart g Z Y)
    {w} (e : g ≫ f = w) (k : SFT.Cart w Z X)
    (hk : d.hom ≫ c.hom = k.hom) :
    (move m d).comp (move m c) = move m k := by
  unfold move bc
  rw [Arrow.Rpush_comp]
  refine Arrow.Rpush_congr ?_ (by rw [← EtSite.map_comp,e]) _ _
  rw [← hk,EtSite.map_comp]
  rfl

abbrev face (c : SFT.Cart f Y X) (m) {x : S.GeomPt} (t : x.Lift f) :=
  (move m c).appAt (q := t.up) (p := x) t.push_up

abbrev view (X : SFT S) (m) (x : S.GeomPt) :=
  (EtSite.map X.π).toStalk (Et.coeff (ZMod m) X.X) x

/-- Evaluating a section which is realized by a class on a chart. -/
lemma edge_face (c : SFT.Cart f Y X) (m) (i) (x : S.pt ℂ)
    (t : (toGeomPt x).Lift f)
    (d : SFT.Cart t.hom (fiber X x) Y)
    (e : d.hom ≫ c.hom = (X.cart x.hom).hom)
    (v : stalk X m i (toGeomPt x)) (a : Et.cohom (ZMod m) Y.X i)
    (h : (view Y m t.up).H i a = (face c m t).H i v) :
    (Et.pull (ZMod m) d.hom).H i a = edge X m i x v := by
  have td : (move m d).base complex = t.up :=
    congrArg (OverPoint.mk _) (Category.id_comp _)
  have h₁ : ((move m d).appAt td).comp (face c m t) = bcRaw X m x :=
    (Arrow.appAt_comp _ _ _ _).symm.trans
      (Arrow.congr_appAt (h' := complex_map x)
        (move_comp _ c d t.fac (X.cart _) e))
  have h₂ : ((move m d).appAt td).comp (view Y m t.up) =
      (view (fiber X x) m complex).comp (Et.pull (ZMod m) d.hom) :=
    (restrict m _).toStalkAt (EtSite.cart d.pb) td
  apply (complexSections _ m i).eq_symm_apply.mpr
  change (view _ m complex).H i _ = (bcRaw X m x).H i v
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← h₂, ← h₁,
    Cx.Hom.comp_H, Cx.Hom.comp_H, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h]

variable {m : ℕ} {i : ℤ}

abbrev Fam (X : SFT S) (m i) (U : S.EtChart) :=
  (EtSite S).Fam (fun x => stalk X m i x) U

/-- A section on U is given, on complex fibers, by restricting
a cohomology class on the family over U. -/
def Spread {U : S.EtChart} (s : Fam X m i U) : Prop :=
  ∃ (Y : SFT U.left) (c : SFT.Cart U.hom Y X)
    (a : Et.cohom (ZMod m) Y.X i),
    ∀ (x : S.pt ℂ) (t : (toGeomPt x).Lift U.hom)
      (d : SFT.Cart t.hom (fiber X x) Y),
      d.hom ≫ c.hom = (X.cart x.hom).hom →
      (Et.pull (ZMod m) d.hom).H i a = edge X m i x (s _ t)

lemma spread_of_cycle
    {U : S.EtChart} (s : (EtSite S).Fam (fun x => ((derived X m).cycles i).stalk x) U)
    (hs : ((derived X m).cycles i).sheets.Good s) :
    Spread (X := X) (fun y t => ((derived X m).cyclesCl i).app y (s y t)) := by
  let Y := X.baseChange U.hom
  let c := X.cart U.hom
  obtain ⟨a,ha⟩ := toStalk_of_cycle (move m c) i
    (fun y => s _ (y.taut U.hom))
    (fun V => (EtSite.map U.hom).pull_good (OverSite.taut_global U V) hs)
  have h (y : S.GeomPt) (t : y.Lift U.hom) :
      (view Y m t.up).H i a =
        (face c m t).H i (((derived X m).cyclesCl i).app _ (s _ t)) := by
    induction y,t using OverPoint.Lift.induction with | taut z => exact ha z
  exact ⟨Y,c,a,fun x t d e => edge_face c m i x t d e _ a (h _ t)⟩

lemma through {K : Type} [Field K] (f : S ⟶ Sp K) [Smooth f]
    (x : S.GeomPt) (v : stalk X m i x) :
    ∃ (U : S.EtChart) (_ : IsAffine U.left) (t : x.Lift U.hom) (s : Fam X m i U),
      (sheaf X m i).Good s ∧ Spread s ∧ s _ t = v := by
  obtain ⟨u,rfl⟩ := (derived X m).cyclesCl_surjective i x v
  obtain ⟨V,l,s,hs,rfl⟩ := ((derived X m).cycles i).sheets.exists_good u
  obtain ⟨U,_,_,t,g,rfl⟩ := refinePt f V l
  exact ⟨U, inferInstance, t, _, ((derived X m).cyclesCl i).map (hs.res g),
    spread_of_cycle _ (hs.res g), rfl⟩

lemma edge_embed {K : Type} [Field K] (f : S ⟶ Sp K) [Smooth f]
    (l : (sheaf X m i).Lisse)
    {x y : S.pt ℂ} (e : EtEmbedding (toGeomPt x) (toGeomPt y))
    (k : SFT.Cart (Sp.map e.hom) (fiber X y) (fiber X x))
    (hk : k.hom ≫ (X.cart x.hom).hom = (X.cart y.hom).hom)
    (v : stalk X m i (toGeomPt x)) :
    (Et.pull (ZMod m) k.hom).H i (edge X m i x v) =
      edge X m i y (e.path.tr l v) := by
  obtain ⟨U,_,t,s,hs,⟨Y,c,a,h⟩,rfl⟩ := through f (toGeomPt x) v
  obtain ⟨d,hd⟩ := lift_cart c t.fac (X.cart x.hom)
  let r := (k.comp d).cast (Site.Gen.ofField_on _ e.comm t).symm
  rw [EtEmbedding.path, Site.Gen.path_tr, Site.Gen.act_good _ hs,
    ← h x t d hd, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Et.pull_comp]
  refine h y _ r ?_
  exact (Category.assoc ..).trans ((congrArg _ hd).trans hk)

abbrev up (X : SFT S) {m m'} (a : ZMod m →+ ZMod m') :
    (derived X m).Hom (derived X m') :=
  (Et.coeffPost _ a).Rpush _

lemma move_up {m'} (a : ZMod m →+ ZMod m') (c : SFT.Cart f Y X) :
    (up Y a).arrow.comp (move m c) = (move m' c).comp (up X a).arrow := by
  unfold up move bc
  rw [Arrow.Rpush_post, Arrow.Rpush_pre]
  refine Arrow.Rpush_congr ?_ rfl _ _
  refine Arrow.ext
    ((Geom.comp_id _).trans (Geom.id_comp _).symm) (fun _ => heq_of_eq ?_)
  rfl

lemma edge_nat {m'} (a : ZMod m →+ ZMod m') (x) (v) :
    (Et.post _ a).H i (edge X m i x v) =
      edge X m' i x (((up X a).app _).H i v) := by
  let Y := fiber X x
  let c := X.cart x.hom
  have h : ((up Y a).app complex).comp (bcRaw X m x) =
      (bcRaw X m' x).comp ((up X a).app (toGeomPt x)) :=
    (Arrow.appAt_comp (move m c) (up Y a).arrow (complex_map x) rfl).symm.trans
      ((Arrow.congr_appAt (move_up a c)).trans
        (Arrow.appAt_comp _ _ rfl (complex_map x)))
  have read : (view Y m complex).H i (edge X m i x v) = (bcRaw X m x).H i v :=
    (complexSections Y m i).apply_symm_apply _
  apply (complexSections Y m' i).eq_symm_apply.mpr
  have h' : ((up Y a).app complex).comp (view Y m complex) =
      (view Y m' complex).comp (Et.post _ a) :=
    (Et.coeffPost _ a).toStalk _ _
  change (view Y m' complex).H i _ = (bcRaw X m' x).H i _
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← h', Cx.Hom.comp_H,
    AddMonoidHom.comp_apply, read, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, h,
    Cx.Hom.comp_H, AddMonoidHom.comp_apply]

abbrev one (m : ℕ) (i : ℤ) (X : SFT S) :
    (single X).Het (ZMod m) i ≃ₗ[ZMod m] Et.cohom (ZMod m) X.X i :=
  singleEX (SFT.forget _) (ZMod m) i X

lemma one_pull (c : SFT.Cart f Y X) (v) :
    one m i Y ((Along.singleCart c).pullHet (ZMod m) i v) =
      (Et.pull (ZMod m) c.hom).H i (one m i X v) :=
  Along.singleEX_pullHet _ _ _ _ _

lemma one_edgeCell (x) (v) : one m i _ (edgeCell X m i x v) = edge X m i x v :=
  (one ..).apply_symm_apply _

lemma edgeCell_nat {m'} (a : ZMod m →+ ZMod m') (x) (v) :
    (single (fiber X x)).postEX (SFT.forget _) i a (edgeCell X m i x v) =
      edgeCell X m' i x (((up X a).app _).H i v) := by
  apply (one ..).injective
  rw [one_edgeCell]
  refine (singleEX_postEX _ _ _ _).trans ?_
  exact (congrArg ((Et.post _ a).H i) (one_edgeCell x v)).trans (edge_nat _ _ _)

lemma edgeCell_of {x} (h : Bijective (edge X m i x)) : Bijective (edgeCell X m i x) :=
  (one ..).symm.bijective.comp h

variable {A : Type} [CommRing A]

lemma edge_curve (K : Type) [Field K] [Countable K] [IsDomain A]
    [Algebra K A] [Algebra.Smooth K A] [Ring.DimensionLEOne A]
    [EtaleAnFacts] [ArtinComparison] [ArtinProper.{1}] [EtLocalBC.{0}]
    [TopSite.LocalSlice.{0,0}] [Betti.AnRegular]
    (Y : SchFT A) (solid : Solid (single Y))
    (m : ℕ) [NeZero m] (i) (x) : Bijective (edge Y m i x) := by
  have q : (bcRaw Y m x).Qiso :=
    ((move m (Y.cart x.hom)).qiso_appAt (complex_map x)).mpr
      ((sound_iff _ (EtSite.cart (Y.cart x.hom).pb)).mpr
        (curve_bc Y K solid m (Y.cart x.hom).pb) _)
  exact (complexSections (fiber Y x) m i).symm.bijective.comp (q i)

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport
