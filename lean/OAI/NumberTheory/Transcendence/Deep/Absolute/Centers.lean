module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Scale
public import OAI.NumberTheory.Transcendence.Geo.Scheme.ZarSites

/-! Centers for diagrams. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep

abbrev valSites : Sites PairScheme where
  obj := ValSite
  map := ValSite.map
  map_id := ValSite.map_id
  map_comp := ValSite.map_comp

lemma valSites_map {X Y : PairScheme} (f : X ⟶ Y) : valSites.map f = ValSite.map f := rfl

variable {I : Type*} [Category* I] {J : Type*} [Category* J]

@[ext]
structure Centers (X : J ⥤ PairScheme) (s : ValScale) (Y : J ⥤ Scheme.{0}) where
  j (i : J) : (X.obj i).left ⟶ Y.obj i
  comm {i k : J} (f : i ⟶ k) : j i ≫ Y.map f = (X.map f).left ≫ j k
  hc (i : J) : HasCenter (X.obj i) s (j i)

namespace Centers

variable {X X' : J ⥤ PairScheme} {s t : ValScale} {Y Y' : J ⥤ Scheme.{0}}

@[implicit_reducible]
def zar (c : Centers X s Y) : (valSites.pre X).Map (zarSites.pre Y) where
  app i := (c.hc i).geom
  naturality {i k} f := (c.hc i).natural_geom (c.hc k) _ _ (c.comm f)

variable (c : Centers X s Y)

lemma zar_app (i) : c.zar.app i = (c.hc i).geom := rfl

def arr : X ⋙ Arrow.leftFunc ⟶ Y where
  app := c.j
  naturality _ _ f := (c.comm f).symm

lemma arr_app (i) : c.arr.app i = c.j i := rfl

lemma natural_zar (c' : Centers X' s Y') (f : X ⟶ X') (g : Y ⟶ Y')
    (w : ∀ i, c.j i ≫ g.app i = (f.app i).left ≫ c'.j i) :
    (zarSites.preMap g).comp c.zar = c'.zar.comp (valSites.preMap f) :=
  Sites.Map.ext (funext fun i => (c.hc i).natural_geom (c'.hc i) _ _ (w i))

def reindex (F : I ⥤ J) : Centers (F ⋙ X) s (F ⋙ Y) where
  j i := c.j (F.obj i)
  comm f := c.comm (F.map f)
  hc i := c.hc (F.obj i)

lemma reindex_zar (F : I ⥤ J) : (c.reindex F).zar = c.zar.pre F := rfl

def bigger (hst : s ≤ t) : Centers X t Y where
  j := c.j
  comm := c.comm
  hc i := (c.hc i).bigger hst

def pull (f : X' ⟶ X) : Centers X' s Y where
  j i := (f.app i).left ≫ c.j i
  comm g := by
    rw [Category.assoc, c.comm, ← Category.assoc, ← Arrow.comp_left, ← f.naturality,
      Arrow.comp_left, Category.assoc]
  hc i := (c.hc i).pull (f.app i)

lemma natural_zar_left (c' : Centers X' s Y) (f : X ⟶ X')
    (w : ∀ i, c.j i = (f.app i).left ≫ c'.j i) :
    c.zar = c'.zar.comp (valSites.preMap f) := by
  simpa using c.natural_zar c' f (𝟙 Y) (by simpa using w)

lemma natural_zar_right (c' : Centers X s Y') (g : Y ⟶ Y')
    (w : ∀ i, c.j i ≫ g.app i = c'.j i) :
    (zarSites.preMap g).comp c.zar = c'.zar := by
  simpa using c.natural_zar c' (𝟙 X) g (by simpa using w)

lemma pull_zar (f : X' ⟶ X) :
    (c.pull f).zar = c.zar.comp (valSites.preMap f) :=
  (c.pull f).natural_zar_left c f (fun _ => rfl)

end Centers
end OAI.NumberTheory.Transcendence.Deep
