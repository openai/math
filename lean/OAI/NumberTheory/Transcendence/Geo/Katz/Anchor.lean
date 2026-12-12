module

public import OAI.NumberTheory.Transcendence.Geo.Log.Comparison

/-!
# Free analytic realization on a probe

An anchor is a continuous map to the complex points of a log scheme,
over one base point. We build a sheaf of local analytic rings on the
domain of the anchor (a "probe") and pull the prelog structure there.
It is pointwise unchanged from `ASheaf`. Any compatible prelog analytic
space mapping to the probe receives a unique lift.

We do not pass to the associated log structure.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

/-! ## Prelog extensions -/

namespace PLRingSh

variable {X Y Z : Site} {f : Geom Y X} {g : Geom Z Y}
variable {P : PLRingSh X} {R : RingSh Y} {Q : PLRingSh Z}
variable {u : RingSh.Map f P.A R}

/-- Extend a prelog map along a ring map. -/
def extendPush (v : RingSh.Map g R Q.A)
    (a : P.Map Q (f.comp g)) (h : a.ring = v.comp u) :
    (P.log.push u).bundle.Map Q g :=
  { ring := v
    log := by
      let b := h ▸ a.log
      exact {
        stalk := fun z => {
          map := (b.stalk z).map
          comm := (b.stalk z).comm
        }
        good := by
          have hh := b.good
          rw [Geom.pull_comp] at hh
          exact hh
      } }

lemma extendPush_comp (v : RingSh.Map g R Q.A)
    (a : P.Map Q (f.comp g)) (h : a.ring = v.comp u) :
    (extendPush v a h).comp (P.log.pushMap u).bundle = a := by
  rcases a with ⟨_, _⟩
  cases h
  rfl

end PLRingSh

namespace Analytic

open HolRing

/-- Base change topologically, leaving stalks alone. -/
def FreeHolData.pre {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {S : Type} [CommRing S] {R : RingSh (TopSite X)}
    {f : C(Y,X)} (D : FreeHolData S R f) (g : C(Z,Y)) :
    FreeHolData S R (f.comp g) where
  σ z := D.σ (g z)
  c z := D.c (g z)
  continuousAt z r hr := (D.continuousAt _ _ hr).comp g.continuous.continuousAt
  base z s := by
    obtain ⟨r, hr, he⟩ := D.base (g z) s
    exact ⟨r, hr, g.continuous.continuousAt.eventually he⟩

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {S : Type} [CommRing S] {R : RingSh (TopSite X)}
  {f : C(Y,X)}

def FreeHolData.preMap (D : FreeHolData S R f) (g : C(Z,Y)) :
    RingSh.Map (TopSite.map g) D.sheaf (D.pre g).sheaf where
  stalk _ := RingHom.id _
  good := Sheets.map_pull_iff.mpr <| fun _ _ h =>
    D.map_regAt (T := (D.pre g).sheaf) g.continuous.continuousAt
      (fun _ => HolRing.Hom.id _)
      (fun _ hv => (D.pre g).unit.regAt hv) h

end Analytic

open Analytic HolRing

namespace Katz

variable {S : Scheme.{0}}

structure Anchor (A : LogFam (.units S)) (s : S.pt ℂ) (Z : Type)
    [TopologicalSpace Z] where
  incl : C(Z, A.π.hom.An s)

namespace Anchor

variable {A : LogFam (.units S)} {s : S.pt ℂ} {Z : Type} [TopologicalSpace Z]
  (i : Anchor A s Z)

def support : C(Z,A.X) := (A.π.hom.anSupport s).comp i.incl

lemma support_apply (z : Z) : i.support z = (i.incl z).1.support := rfl

abbrev geom : Geom (TopSite Z) A.site := TopSite.map i.support

abbrev data : FreeHolData (S.Os s.support) A.X.𝒪 i.support :=
  (A.π.hom.anData s).pre i.incl

/-- Analytic sheaf on the probe. -/
@[implicit_reducible]
def O : RingSh.{0,0} (TopSite Z) :=
  { i.data.sheaf with
    stalk := fun z => A.π.hom.AOs (i.incl z)
    instCommRing := fun _ => inferInstance }

instance (z : Z) : Algebra ℂ (i.O z) := inferInstanceAs (Algebra ℂ (A.π.hom.AOs _))
instance (z : Z) : HolRing (i.O z) := inferInstanceAs (HolRing (A.π.hom.AOs _))
instance : i.O.IsHol := inferInstanceAs i.data.sheaf.IsHol

def rho : RingSh.Map (TopSite.map i.incl) (A.π.hom.ASheaf s) i.O where
  stalk _ := RingHom.id _
  good := ((A.π.hom.anData s).preMap i.incl).good

lemma rho_stalk (z : Z) : i.rho z = RingHom.id _ := rfl
lemma rho_isHol : i.rho.IsHol := fun _ => (Hom.id _).isHom

def toO : RingSh.Map i.geom A.X.𝒪 i.O where
  stalk z := A.π.hom.anOs (i.incl z)
  good := i.data.unit.good

lemma toO_stalk (z : Z) : i.toO z = A.π.hom.anOs (i.incl z) := rfl

lemma toO_raw (r : A.X.𝒪.Raw) :
    i.toO.rawMap r = i.rho.rawMap ((A.π.hom.anUnit s).rawMap r) := rfl

lemma value_toO (r : A.X.𝒪.Raw) (z : Z) :
    value (i.toO.rawMap r z) = (i.incl z).1.eval r :=
  A.π.hom.value_anRaw _ _

lemma toO_isOverPoint : A.IsOverPoint i.toO s :=
  fun _ _ => A.π.hom.anRaw_base _ _

abbrev pl : PLRingSh (TopSite Z) where
  A := i.O
  log := A.log.push i.toO

abbrev unit : A.total.PL.Map i.pl i.geom :=
  (A.log.pushMap i.toO).bundle

lemma unit_allows : A.diff.Allows (DiffSh.hol i.pl.log) i.unit.log :=
  i.toO_isOverPoint.allows _

variable {Y : Type} [TopologicalSpace Y] {Q : PLRingSh (TopSite Y)}
  [∀ y : Y, Algebra ℂ (Q.A y)] [∀ y : Y, HolRing (Q.A y)]

structure Compatible (k : C(Y,Z)) (v : A.total.PL.Arrow Q) : Prop where
  base : v.base = i.geom.comp (TopSite.map k)
  val (r : A.X.𝒪.Raw) (y : Y) :
    value (v.toMap.ring.rawMap r y) = (i.incl (k y)).val.eval r
  scalar (g : S.Raw) (y : Y) :
    v.toMap.ring.rawMap (A.π.hom.rawMap g) y = algebraMap ℂ _ (s.eval g)

private theorem exists_lift_stalk (y : Y) (x : Z)
    (u : A.X.Os (i.support x) →+* Q.A y)
    (hv : ∀ r : A.X.Raw, value (u (r (i.support x))) = (i.incl x).val.eval r)
    (hs : ∀ g, u (A.π.hom.rawMap g (i.support x)) = algebraMap ℂ _ (s.eval g)) :
    ∃ φ : Hom (i.O x) (Q.A y), ∀ a, φ (i.toO x a) = u a := by
  have hv' : ∀ a, value (u a) = (i.incl x).val.evalOs a := by
    intro a
    obtain ⟨r,-,rfl⟩ := A.X.exists_regAt a
    exact hv r
  have hs' : ∀ b, u (A.π.hom.baseOs (i.incl x) b) = algebraMap ℂ _ (s.evalOs b) := by
    intro b
    obtain ⟨g,-,rfl⟩ := S.exists_regAt b
    rw [Scheme.Hom.baseOs_raw]; exact hs g
  exact ⟨_, A.π.hom.liftAOs_anOs (i.incl x) u hv' hs'⟩

variable {i} {k : C(Y,Z)} {v : A.total.PL.Arrow Q}

namespace Compatible

variable [Q.A.IsHol]

theorem exists_lift (h : i.Compatible k v) :
    ∃ f : i.pl.Map Q (TopSite.map k),
      f.ring.IsHol ∧ f.arrow.comp i.unit.arrow = v := by
  rcases v with ⟨b,p⟩
  obtain rfl : b = i.geom.comp _ := h.base
  choose φ hφ using fun y => i.exists_lift_stalk y (k y) (p.ring y)
    (fun r => h.val r y) (fun g => h.scalar g y)
  let f : RingSh.Map (TopSite.map k) i.O Q.A := {
    stalk := fun y => (φ y).toRingHom
    good := Sheets.map_pull_iff.mpr fun _ _ hr => by
      apply i.data.map_regAt k.continuous.continuousAt φ _ hr
      intro r hr
      have e : (fun y => φ y (i.data.gen r (k y))) = p.ring.rawMap r :=
        funext fun y => hφ y _
      change Q.A.RegAt _ (fun y => φ y (i.data.gen r (k y)))
      rw [e]
      let c := p.ring.castBase (TopSite.map_comp i.support k).symm
      rw [← p.ring.castBase_rawMap (TopSite.map_comp i.support k).symm]
      exact c.regAt hr
  }
  have hf : p.ring = f.comp i.toO :=
    RingSh.Map.ext_raw fun r => funext fun y => (hφ y _).symm
  refine ⟨PLRingSh.extendPush f p hf, fun y => (φ y).isHom, ?_⟩
  exact congrArg PLRingSh.Map.arrow (PLRingSh.extendPush_comp f p hf)

def lift (h : i.Compatible k v) : i.pl.Map Q (TopSite.map k) :=
  h.exists_lift.choose

lemma lift_isHol (h : i.Compatible k v) : h.lift.ring.IsHol :=
  h.exists_lift.choose_spec.1

lemma lift_unit (h : i.Compatible k v) : h.lift.arrow.comp i.unit.arrow = v :=
  h.exists_lift.choose_spec.2

end Compatible

lemma ext (f g : i.pl.Arrow Q) (he : f.base = g.base)
    (hf : f.toMap.ring.IsHol) (hg : g.toMap.ring.IsHol)
    (h : f.comp i.unit.arrow = g.comp i.unit.arrow) : f = g := by
  rcases f with ⟨k,f⟩
  rcases g with ⟨l,g⟩
  cases he
  suffices f = g by cases this; rfl
  have w : f.comp i.unit = g.comp i.unit := PLRingSh.Map.arrow_injective h
  apply PLRingSh.Map.ext_stalk
  intro y
  apply PLRing.Hom.ext
  · have e : ofIsHom _ (hf y) = ofIsHom _ (hg y) :=
      A.π.hom.AOs_ext _ fun r => congrArg (fun t => t.ring y r) w
    exact congrArg (fun φ => φ.toRingHom) e
  · exact MonoidHom.ext fun m => congrArg (fun t => (t.stalk y).map m) w

lemma compatible_self (i : Anchor A s Z) :
    i.Compatible (.id _) i.unit.arrow where
  base := by rw [TopSite.map_id, Geom.comp_id]; rfl
  val := i.value_toO
  scalar := i.toO_isOverPoint

variable {T : Scheme.{0}} {B : LogFam (.units T)} {t : T.pt ℂ}
  {i' : Anchor B t Y}

lemma Compatible.change {ψ : B.total.PL.Arrow Q}
    (hp : i'.Compatible (.id _) ψ)
    (u : T ⟶ S) (hu : u.pt t = s)
    (f : B.total ⟶ A.total) (hf : f.hom ≫ A.π.hom = B.π.hom ≫ u)
    (matchPts : ∀ y, (i.incl (k y)).val = f.hom.pt (i'.incl y).val) :
    i.Compatible k (ψ.comp f.pl.arrow) where
  base := by
    change f.geom.comp ψ.base = _
    rw [hp.base, TopSite.map_id, Geom.comp_id]
    change (TopSite.map _).comp (TopSite.map _) = (TopSite.map _).comp _
    rw [← TopSite.map_comp, ← TopSite.map_comp]
    refine congrArg _ (ContinuousMap.ext fun y => ?_)
    exact congrArg Scheme.pt.support (matchPts y).symm
  val r y := by
    rw [matchPts, Scheme.pt.eval_pt]
    exact hp.val (f.hom.rawMap r) y
  scalar g y := by
    change ψ.toMap.ring.rawMap (f.hom.rawMap (A.π.hom.rawMap g)) y = _
    rw [← RingHom.comp_apply f.hom.rawMap, ← Scheme.Hom.comp_rawMap, hf, Scheme.Hom.comp_rawMap,
      RingHom.comp_apply, hp.scalar, ← Scheme.pt.eval_pt, hu]

end Anchor

end Katz

namespace PLRingSh.Arrow

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {P : PLRingSh (TopSite X)} {Q : PLRingSh (TopSite Y)} {R : PLRingSh (TopSite Z)}
  [∀ x : X, Algebra ℂ (P.A x)] [∀ x : X, HolRing (P.A x)]
  [∀ y : Y, Algebra ℂ (Q.A y)] [∀ y : Y, HolRing (Q.A y)]
  [∀ z : Z, Algebra ℂ (R.A z)] [∀ z : Z, HolRing (R.A z)]

abbrev IsHol (f : P.Arrow Q) : Prop := f.toMap.ring.IsHol

lemma IsHol.id : (Arrow.id P).IsHol := fun _ => (Hom.id _).isHom

lemma IsHol.comp {f : P.Arrow Q} {g : Q.Arrow R} (hg : g.IsHol) (hf : f.IsHol) :
    (g.comp f).IsHol := fun z => (hg z).comp (hf _)

end PLRingSh.Arrow

namespace Analytic

variable {J : Type*} [Category* J]

structure PLCoeffs (Z : J ⥤ TopCat.{0}) where
  pl : PLRingCoeffs.{0,0,0} (topSites.pre Z)
  [alg : ∀ (i : J) (z : Z.obj i), Algebra ℂ ((pl.obj i).A z)]
  [hol : ∀ (i : J) (z : Z.obj i), HolRing ((pl.obj i).A z)]
  [isHol : ∀ i, (pl.obj i).A.IsHol]
  move_isHol : ∀ {i j} (a : i ⟶ j), (pl.move a).arrow.IsHol

attribute [instance] PLCoeffs.alg PLCoeffs.hol PLCoeffs.isHol

namespace PLCoeffs

variable {Z Y : J ⥤ TopCat.{0}}

abbrev absDiff (P : PLCoeffs Z) : DiffCoeffs P.pl where
  obj _ := DiffSh.hol _
  move a := DiffSh.allows_hol (P.move_isHol a) _

lemma abs_allows {P : PLCoeffs Z} {Q : PLCoeffs Y}
    {k : Y ⟶ Z} {v : PLRingCoeffs.Map (topSites.preMap k) P.pl Q.pl}
    (hv : ∀ i, (v.app i).ring.IsHol) :
    P.absDiff.Allows Q.absDiff v := fun i => DiffSh.allows_hol (hv i) _

end PLCoeffs
end Analytic

namespace Katz

variable {J : Type*} [Category* J] {S : Scheme.{0}}
  {F : J ⥤ LogFam (.units S)} {s : S.pt ℂ} {Z : J ⥤ TopCat.{0}}

structure Anchors (F : J ⥤ LogFam (.units S)) (s : S.pt ℂ) (Z : J ⥤ TopCat.{0}) where
  obj (i : J) : Anchor (F.obj i) s (Z.obj i)
  move {i j : J} (a : i ⟶ j) (z : Z.obj i) :
    ((obj j).incl (Z.map a z)).val = (F.map a).hom.hom.pt ((obj i).incl z).val

namespace Anchors


variable (L : Anchors F s Z)

lemma moveOK {i j : J} (a : i ⟶ j) :
    (L.obj j).Compatible (Z.map a).hom
      ((L.obj i).unit.arrow.comp ((LogFam.pls F).move a).arrow) :=
  (L.obj i).compatible_self.change (𝟙 _) (Scheme.pt.pt_id _) _ (F.map a).w_hom (L.move a)

def arrow {i j : J} (a : i ⟶ j) :
    (L.obj j).pl.Map (L.obj i).pl ((topSites.pre Z).map a) :=
  (L.moveOK a).lift

lemma arrow_isHol {i j : J} (a : i ⟶ j) : (L.arrow a).arrow.IsHol :=
  (L.moveOK a).lift_isHol

lemma arrow_square {i j : J} (a : i ⟶ j) :
    (L.arrow a).arrow.comp (L.obj j).unit.arrow =
      (L.obj i).unit.arrow.comp ((LogFam.pls F).move a).arrow :=
  (L.moveOK a).lift_unit

open PLRingSh.Arrow in
@[implicit_reducible]
def hol : PLCoeffs Z where
  pl := {
    obj := fun i => (L.obj i).pl
    move := L.arrow
    move_id := fun i =>
      Anchor.ext _ _ ((topSites.pre Z).map_id i) (L.arrow_isHol _) IsHol.id <| by
        rw [arrow_square, id_comp, PLRingCoeffs.move_id, comp_id]
    move_comp := fun a b =>
      Anchor.ext _ _ ((topSites.pre Z).map_comp a b) (L.arrow_isHol _)
        ((L.arrow_isHol a).comp (L.arrow_isHol b)) <| by
        rw [comp_assoc, arrow_square, arrow_square, ← comp_assoc, arrow_square,
          comp_assoc, PLRingCoeffs.move_comp]
  }
  alg _ _ := inferInstance
  hol _ _ := inferInstance
  isHol _ := inferInstance
  move_isHol := L.arrow_isHol

abbrev unit : (LogFam.pls F).Arrow L.hol.pl where
  app i := (L.obj i).unit.arrow
  naturality _ := L.arrow_square _

lemma abs_allows : (LogFam.diffs F).Allows L.hol.absDiff L.unit.toMap :=
  fun i => (L.obj i).unit_allows

variable {Y : J ⥤ TopCat.{0}} {Q : PLCoeffs Y}

@[implicit_reducible] def Compatible (k : Y ⟶ Z) (g : (LogFam.pls F).Arrow Q.pl) : Prop :=
  ∀ i, (L.obj i).Compatible (k.app i).hom (g.app i)

namespace Compatible

variable {L} {k : Y ⟶ Z} {g : (LogFam.pls F).Arrow Q.pl}
attribute [local implicit_reducible] Sites.preMap
open PLRingSh.Arrow in
def lift (h : L.Compatible k g) :
    PLRingCoeffs.Map (topSites.preMap k) L.hol.pl Q.pl where
  app i := (h i).lift
  naturality {i j} a := Anchor.ext _ _
    ((topSites.preMap k).naturality a).symm
    ((Q.move_isHol a).comp (h j).lift_isHol)
    (IsHol.comp (h i).lift_isHol (L.arrow_isHol a))
    (by
      rw [comp_assoc, (h j).lift_unit, comp_assoc]
      change _ = comp _ ((L.arrow a).arrow.comp _)
      rw [L.arrow_square, ← comp_assoc, (h i).lift_unit]
      exact g.naturality a)

lemma lift_isHol (h : L.Compatible k g) (i : J) :
    (h.lift.app i).ring.IsHol := (h i).lift_isHol

lemma lift_unit (h : L.Compatible k g) : h.lift.arrow.comp L.unit = g :=
  PLRingCoeffs.Arrow.ext (funext fun i => (h i).lift_unit)

end Compatible
end Anchors

/-! ### Comparison to a fiber -/

open Geo LogFam


variable {K : Type} [CommRing K] (κ : K →+* ℂ) (Y : J ⥤ SchFT K)

@[implicit_reducible]
def fiber : PLCoeffs (Y ⋙ SFT.anFunctor (Sp.pt κ)) where
  pl := DiffSpace.pls (Y ⋙ holSpaces κ)
  alg i := inferInstanceAs (∀ x, Algebra ℂ (HolSheaf ((Y.obj i).π.An (Sp.pt κ)) x))
  hol i := inferInstanceAs (∀ x, HolRing (HolSheaf ((Y.obj i).π.An (Sp.pt κ)) x))
  isHol i := inferInstanceAs (HolSheaf ((Y.obj i).π.An (Sp.pt κ))).IsHol
  move_isHol a := ((SFT.anPlotFunctor (Sp.pt κ)).map (Y.map a)).mapHol_isHol

def cmp : (pls (Y ⋙ ofSFT _)).Arrow (fiber κ Y).pl :=
  DiffSpace.plsArrow (Functor.whiskerLeft Y (compareSpaces κ))

lemma cmp_allows : (diffs (Y ⋙ ofSFT _)).Allows
    (fiber κ Y).absDiff (cmp κ Y).toMap :=
  DiffSpace.allows (Functor.whiskerLeft Y (compareSpaces κ))

abbrev fiberAnchor (j : J) : Anchor ((Y ⋙ ofSFT _).obj j)
    (Sp.pt κ) ((Y ⋙ SFT.anFunctor (Sp.pt κ)).obj j) where
  incl := .id _

lemma cmp_compatible (j : J) :
    (fiberAnchor κ Y j).Compatible (.id _) ((cmp κ Y).app j) where
  base := by rw [TopSite.map_id, Geom.comp_id]; rfl
  val r x := (Y.obj j).π.value_anHolMap _ _
  scalar := anHolMap_isOverPoint ((Y ⋙ ofSFT _).obj j) (Sp.pt κ)

/-- Specialization data defines a map out of the analytic model. -/
lemma Anchors.compatible_cmp {T : LogSch} {G : J ⥤ LogFam T}
    {p : T ⟶ LogSch.units S} (L : Anchors (G ⋙ post p) s Z)
    {u : LogSch.units (Sp K) ⟶ T}
    (a : DMap (Y ⋙ ofSFT _) G u)
    (hu : (u ≫ p).hom.pt (Sp.pt κ) = s)
    (k : Y ⋙ SFT.anFunctor (Sp.pt κ) ⟶ Z)
    (matchPts : ∀ j x, ((L.obj j).incl (k.app j x)).val =
      (a.app j).hom.hom.pt x.val) :
    L.Compatible k ((cmp κ Y).comp a.plsMap.arrow) := by
  intro j
  have h : (a.app j).hom ≫ ((G ⋙ post p).obj j).π =
      ((Y ⋙ ofSFT _).obj j).π ≫ u ≫ p := by
    change _ ≫ _ ≫ _ = _
    rw [← Category.assoc, (a.app j).w, Category.assoc]
  exact (cmp_compatible κ Y j).change (i := L.obj j) (k := (k.app j).hom) _ hu (a.app j).hom
    (congrArg LogSch.Hom.hom h) (matchPts j)

end Katz

end OAI.NumberTheory.Transcendence
