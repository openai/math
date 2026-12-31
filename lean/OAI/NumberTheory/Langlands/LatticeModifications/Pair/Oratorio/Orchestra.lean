module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.Air.AirPacked
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.Spectator
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Aspect
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed.SeedBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Seeds in fog assembled out of families of stations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio

open Gauge DG
open scoped Ac

/-- Spectator category. -/
structure Venue where
  S : Ac.{0}
  [abel : Abel S]
  [tensor : Tensor S]
  [len : Measured S]
  [measured : TensorMeasured S]

attribute [instance] Venue.abel Venue.tensor Venue.len Venue.measured

/-- Enhanced station. -/
structure Player (v : Venue) (s : Format) where
  C : DGCat.{0}
  [stable : Stable C]
  w : AF v.S C.triCat.ac
  insert (B b : v.S) (h : len v.S B = 1) : IsoA (w (B ⊗ₒ b)) (w b)
  x : Station (S := v.S) ⟨C.triCat, w, insert⟩ s
  good : x.Good

attribute [instance] Player.stable

abbrev Player.base {v : Venue} {s : Format} (p : Player v s) : Base v.S :=
  ⟨p.C.triCat,p.w,p.insert⟩

variable {I : Type} {g : Gauge I} {v : I → Venue} {s : Format}

abbrev house (v : I → Venue) := Ac.pi (fun i => (v i).S)

abbrev tempo (g : Gauge I) (v : I → Venue) := g.rhythm (fun i => (v i).S)


/-- Family of enhanced stations, equipped with sound scope. -/
structure Orchestra [Serre.Available.{0}] (g : Gauge I) (v : I → Venue) (s : Format) where
  p : ∀ i, Player (v i) s
  scope : Scope g (C := fun i => (p i).C) (fun i => (p i).x.price) (fun i => (p i).x.screen)
  sound : scope.Sound

namespace Orchestra

variable [Serre.Available.{0}]

@[instance_reducible]
def gather [ScopeAPI] (g : Gauge I) (p : ∀ i, Player (v i) s) : Orchestra g v s :=
  have h := ScopeAPI.scope g (C := fun i => (p i).C) _ _ (fun i => (p i).good.projects)
  ⟨p,h.choose,h.choose_spec⟩

variable (x : Orchestra g v s)

abbrev X (i) := (x.p i).x
abbrev P : BUP.Prices (fun i => (x.p i).C) := fun i => (x.X i).price
abbrev C := g.world x.P
abbrev E (i) := (x.X i).coeff
abbrev G := x.scope.screen.grid

abbrev L : Layout (house v) s :=
  ⟨fun l => Ac.piObj fun i => (x.X i).wire l,
    fun t n => Ac.piMor fun i => (x.X i).edge t n, s.box⟩

@[instance_reducible]
def posAir (T : ∀ i, (x.p i).C.triCat.ac) (h : ∀ i, (x.X i).grid.Pos (T i)) : g.Air x.P :=
  ⟨fun i => (x.p i).C.triCat.unpack (T i),
    _,_,.of_forall (fun i => (x.p i).good.projects.phases (h i))⟩

abbrev root (a : house v) := x.posAir _ (fun i => (x.p i).good.pos (a i))


@[instance_reducible]
def base : AF (house v) x.C.ac where
  obj a := (x.root a).obj
  map {a b} f := (x.root a).arrow (x.root b) (fun i => (x.p i).w.map (f.coord i))
  map_aid a := by
    refine Eq.trans ?_ (x.root a).arrow_aid
    exact Air.arrow_congr _ _ fun i => (x.p i).w.map_aid _
  map_seq f h := by
    erw [← Air.arrow_seq]
    exact Air.arrow_congr _ _ fun i => (x.p i).w.map_seq _ _
  map_add f h := by
    erw [← Air.arrow_add]
    exact Air.arrow_congr _ _ fun i => (x.p i).w.map_add _ _

abbrev view (l : s.Label) (A : g.Air x.P) :
    IsoA (x.G.eval l A.obj)
      (g.obj fun i => (x.X i).grid.eval l (A.component i)) :=
  (x.scope.compare l).app A
abbrev real := g.castMap (fun i => (x.X i).real)


lemma aspect (l) (A B : g.Air x.P) (f : ∀ i, Mor (A.component i) (B.component i)) :
    Aspect (x.view l A) (x.view l B) ((x.G.eval l).map (A.arrow B f))
      (fun i => ((x.X i).grid.eval l).map (f i)) :=
  (x.scope.compare l).aspect A B (fun i => (f i).untri)

def patch (l) (a : house v) :
    IsoA (x.real (x.L.wire l ⊗ₒ a)) (x.G.eval l (x.base a)) :=
  (g.iso fun i => (x.X i).seed.run l (a i)).trans (x.view l (x.root a)).symm

lemma patch_recipe (l) (a : house v) :
    Aspect (.refl _) (x.view l (x.root a)) (x.patch l a).hom
      (fun i => ((x.X i).seed.run l (a i)).hom) :=
  Aspect.toIso (x.view l (x.root a)) (fun i => (x.X i).seed.run l (a i))

lemma patch_natural (l) {a b} (f : Mor a b) :
    x.real.map (x.L.wire l ◁ₐ f) ≫ₐ (x.patch l b).hom =
    (x.patch l a).hom ≫ₐ (x.G.eval l).map (x.base.map f) :=
  ((Aspect.raw g (fun i => (x.X i).real.map ((x.X i).wire l ◁ₐ f.coord i))).seq
      (x.patch_recipe l b)).eq
    ((x.patch_recipe l a).seq
      (x.aspect l (x.root a) (x.root b) (fun i => (x.p i).w.map (f.coord i))))
    (fun i => (x.X i).seed.run_natural l (f.coord i))

@[instance_reducible]
def seed : Seed x.L x.G :=
  ⟨x.base,x.real,fun l => ⟨x.patch l,fun f => x.patch_natural l f⟩⟩


lemma edge (a : house v) (t : s.Test) (n : ℕ) :
    (x.seed.run _ a).hom ≫ₐ x.G.edge (x.seed.w a) t n =
      x.seed.real.map (x.L.edge t n ▷ₐ a) ≫ₐ (x.seed.run _ a).hom := by
  have k : Aspect (x.view _ (x.root a)) (x.view _ (x.root a))
      (x.G.edge (x.root a).obj t n)
      (fun i => (x.X i).grid.edge ((x.p i).w (a i)) t n) :=
    x.scope.edge (x.root a) t n
  exact ((x.patch_recipe _ a).seq k).eq
    ((Aspect.raw g (fun i => (x.X i).real.map ((x.X i).edge t n ▷ₐ (a i)))).seq
      (x.patch_recipe _ a)) (fun i => (x.p i).good.edge (a i) t n)

lemma sub {X : house v} {U : Sb X} {u} (hu : Coords U u) :
    x.seed.real.sub U = g.sub (fun i => (x.X i).real.sub (u i)) :=
  g.castSub (fun i => (x.p i).good.scale) hu

lemma scale (a : house v) :
    g.cost x.E (x.seed.real a) = (tempo g v).ℓ a :=
  g.castCost (fun i => (x.p i).good.scale) a

lemma detector : (tempo g v).ℓ.Detects x.seed.real :=
  g.castDetector (fun i => (x.p i).good.scale)

lemma pos [BUP.Law] (a : house v) : x.G.Pos (x.seed.w a) :=
  x.scope.pos (x.root a) (.of_forall fun i => (x.p i).good.pos (a i))

lemma grid_good : x.G.Good := x.sound.sees.good

end Orchestra
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio
