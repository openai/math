module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Centers
public import OAI.NumberTheory.Transcendence.Deep.Absolute.LogScale
public import OAI.NumberTheory.Transcendence.Deep.TraySh.PLDiagramGeom

/-! Log pre-ring diagram of valuation sites; pull from log centers. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep

open ValSite

@[implicit_reducible]
def valPL (s : ValScale) : PLRingCoeffs valSites where
  obj X := scalePL X s
  move f := (logScaleMap s f).bundle
  move_id X := PLRingSh.Arrow.ext (map_id X) (fun _ => by rfl)
  move_comp f g := PLRingSh.Arrow.ext (map_comp f g) (fun _ => by rfl)

lemma valPL_obj (s : ValScale) (X) : (valPL s).obj X = scalePL X s := rfl

lemma valPL_move (s : ValScale) {X Y} (f : X ⟶ Y) :
    (valPL s).move f = (logScaleMap s f).bundle := rfl

variable {s t : ValScale}

def valPLIncl (hst : s ≤ t) : (valPL s).Hom (valPL t) :=
  PLRingCoeffs.vertical (fun X => (logInclScale X hst).bundle) (fun _ _ => rfl)

lemma valPLIncl_app (hst : s ≤ t) (X) :
    (valPLIncl hst).app X = (logInclScale X hst).bundle := rfl

lemma HasLogCenter.natural_pl
    {X X' : PairScheme} {Y Y' : LogSch} {j : X.left ⟶ Y.X} {j' : X'.left ⟶ Y'.X}
    (h : HasLogCenter X s Y j) (h' : HasLogCenter X' s Y' j')
    (f : X ⟶ X') (g : Y ⟶ Y') (w : j ≫ g.hom = f.left ≫ j') :
    h.pl.arrow.comp g.pl.arrow = ((valPL s).move f).arrow.comp h'.pl.arrow :=
  PLRingSh.Arrow.raw_ext (h.natural_geom h'.toHasCenter f _ w)
    (PLRing.Hom.ext (RingHom.ext (h.natural_raw h'.toHasCenter f _ w))
      (MonoidHom.ext (h.natural_log h' f g w)))

variable {I : Type*} [Category* I] {J : Type*} [Category* J]

@[ext]
structure LogCenters (X : J ⥤ PairScheme) (s : ValScale) (Y : J ⥤ LogSch)
    extends Centers X s (Y ⋙ LogSch.forget) where
  trivialAt (i : J) (x : (X.obj i).left) : (Y.obj i).TrivialAt (j i x)

namespace LogCenters

variable {X X' : J ⥤ PairScheme} {Y Y' : J ⥤ LogSch}
variable (c : LogCenters X s Y)

abbrev inc (i) : (X.obj i).left ⟶ (Y.obj i).X := c.j i

lemma has (i : J) : HasLogCenter (X.obj i) s (Y.obj i) (c.inc i) :=
  ⟨c.hc i, c.trivialAt i⟩

def mk' (j : ∀ i, (X.obj i).left ⟶ (Y.obj i).X)
    (comm : ∀ {i k} (f : i ⟶ k), j i ≫ (Y.map f).hom = (X.map f).left ≫ j k)
    (h : ∀ i, HasLogCenter (X.obj i) s (Y.obj i) (j i)) :
    LogCenters X s Y where
  j := j
  comm := comm
  hc i := (h i).toHasCenter
  trivialAt i := (h i).trivialAt

lemma comm_hom {i k} (f : i ⟶ k) : c.inc i ≫ (Y.map f).hom = (X.map f).left ≫ c.inc k :=
  c.comm f

abbrev sitesMap : (valSites.pre X).Map (LogSch.sites Y) := c.zar

def pl : PLRingCoeffs.Map c.sitesMap (LogSch.pls Y) ((valPL s).reindex X) where
  app i := (c.has i).pl
  naturality {i k} f := ((c.has i).natural_pl (c.has k) _ _ (c.comm_hom f)).symm

lemma pl_app (i : J) : c.pl.app i = (c.has i).pl := rfl

lemma natural_pl (c' : LogCenters X' s Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (w : ∀ i, c.inc i ≫ (g.app i).hom = (f.app i).left ≫ c'.inc i) :
    c.pl.arrow.comp (LogSch.plsMap g).arrow = ((valPL s).preMap f).arrow.comp c'.pl.arrow :=
  PLRingCoeffs.Arrow.ext (funext fun i => (c.has i).natural_pl (c'.has i) _ _ (w i))

lemma natural_pl_left (c' : LogCenters X' s Y) (f : X ⟶ X')
    (w : ∀ i, c.inc i = (f.app i).left ≫ c'.inc i) :
    c.pl.arrow = ((valPL s).preMap f).arrow.comp c'.pl.arrow := by
  simpa using c.natural_pl c' f (𝟙 Y) (by simpa using w)

lemma natural_pl_right (c' : LogCenters X s Y') (g : Y ⟶ Y')
    (w : ∀ i, c.inc i ≫ (g.app i).hom = c'.inc i) :
    c.pl.arrow.comp (LogSch.plsMap g).arrow = c'.pl.arrow := by
  simpa using c.natural_pl c' (𝟙 X) g (by simpa using w)

def reindex (F : I ⥤ J) : LogCenters (F ⋙ X) s (F ⋙ Y) where
  toCenters := c.toCenters.reindex F
  trivialAt i := c.trivialAt (F.obj i)

lemma reindex_pl (F : I ⥤ J) : (c.reindex F).pl = c.pl.reindex F := rfl

def bigger (hst : s ≤ t) : LogCenters X t Y where
  toCenters := c.toCenters.bigger hst
  trivialAt := c.trivialAt

def pull (f : X' ⟶ X) : LogCenters X' s Y where
  toCenters := c.toCenters.pull f
  trivialAt i x := c.trivialAt i ((f.app i).left x)

lemma pull_pl (f : X' ⟶ X) :
    (c.pull f).pl.arrow = ((valPL s).preMap f).arrow.comp c.pl.arrow :=
  (c.pull f).natural_pl_left c f (fun _ => rfl)

end LogCenters

end OAI.NumberTheory.Transcendence.Deep
