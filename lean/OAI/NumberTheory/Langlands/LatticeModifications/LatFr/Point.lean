module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Ring

/-!
# Frames of lattices

We always give a frame by specifying the map *to coordinates*. The
jet group acts from the left.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {l m : ℕ∞} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable (p n) in
/-- A lattice with a frame at precision `l`. -/
structure LatFr (l : ℕ∞) (R : Type) [CommRing R] where
  lat : Lat p n R
  coord : lat.sub →ₛₗ[JetRing.of (p := p) (l := l) (R := R)] (Fin n → JetRing p l R)
  bc : IsBC coord

namespace LatFr

@[ext]
lemma ext {x y : LatFr p n l R} (h : x.lat = y.lat)
    (e : ∀ a ha ha', x.coord ⟨a,ha⟩ = y.coord ⟨a,ha'⟩) : x = y := by
  obtain ⟨L,c,_⟩ := x
  obtain ⟨M,d,_⟩ := y
  cases h
  have : c = d := LinearMap.ext fun _ => e _ _ _
  cases this; rfl

/-- Lower the precision. -/
def lower (h : l ≤ m) (x : LatFr p n m R) : LatFr p n l R := by
  have : RingHomCompTriple (JetRing.of (p := p) (R := R)) (JetRing.lower h) JetRing.of :=
    ⟨RingHom.ext fun _ => JetRing.lower_of h _⟩
  exact ⟨x.lat, _, (isBC_latEntry (Fin n) (JetRing.lower h)).comp x.bc⟩

@[simp] lemma lower_lat (h : l ≤ m) (x : LatFr p n m R) : (lower h x).lat = x.lat := rfl

@[simp] lemma lower_coord (h : l ≤ m) (x : LatFr p n m R) (a : x.lat.sub) (i) :
    (lower h x).coord a i = JetRing.lower h (x.coord a i) := rfl

@[simp] lemma lower_refl (x : LatFr p n l R) : lower le_rfl x = x :=
  ext rfl fun _ _ _ => funext fun _ => JetRing.lower_refl _

lemma lower_lower {d : ℕ∞} (h : l ≤ m) (g : m ≤ d) (x : LatFr p n d R) :
    lower h (lower g x) = lower (h.trans g) x :=
  ext rfl fun _ _ _ => funext fun _ => JetRing.lower_lower h g _

section
variable [ZeroCast S p] [PerfectRing S p] (f : R →+* S) (x : LatFr p n l R)

local instance c1 : RingHomCompTriple (JetRing.of (p := p) (l := l)) (JetRing.map f)
    ((JetRing.map f).comp JetRing.of) := ⟨rfl⟩

local instance c2 : RingHomCompTriple (WittVector.map (p := p) f) (JetRing.of (l := l))
    ((JetRing.map f).comp JetRing.of) :=
  ⟨RingHom.ext fun _ => (JetRing.map_of ..).symm⟩

/-- Base change of frames. -/
def map : LatFr p n l S where
  lat := x.lat.map f
  coord := (x.lat.isBC_baseMap f).liftₛₗ JetRing.of ((latEntry _ (JetRing.map f)).comp x.coord)
  bc := by
    apply (x.lat.isBC_baseMap f).of_comp
    convert (isBC_latEntry _ (JetRing.map f)).comp x.bc using 1
    ext; simp

@[simp] lemma map_lat : (map f x).lat = x.lat.map f := rfl

lemma map_coord (a : x.lat.sub) (h) (i) :
    (map f x).coord ⟨Lat.mapVec f a.val, h⟩ i = JetRing.map f (x.coord a i) := by
  change ((x.lat.isBC_baseMap f).liftₛₗ _ ((latEntry _ (JetRing.map f)).comp x.coord))
    (x.lat.baseMap f a) i = _
  rw [IsBC.liftₛₗ_apply]; rfl

lemma coord_of_map (a : x.lat.sub) (b : (map f x).lat.sub)
    (e : b.val = Lat.mapVec f a.val) (i) :
    (map f x).coord b i = JetRing.map f (x.coord a i) := by
  obtain ⟨b,h⟩ := b
  cases e
  exact map_coord _ _ _ _ _

lemma map_eq (y : LatFr p n l S) (hy : x.lat.map f = y.lat)
    (h : ∀ (a : x.lat.sub) h i, y.coord ⟨Lat.mapVec f a.val, h⟩ i = JetRing.map f (x.coord a i)) :
    map f x = y := by
  obtain ⟨M,c,_⟩ := y
  cases hy
  have e : (map f x).coord = c :=
    (x.lat.isBC_baseMap f).ext fun a => funext fun i => (map_coord f x a _ i).trans (h a _ i).symm
  cases e; rfl

lemma map_lower (h : l ≤ m) (x : LatFr p n m R) :
    map f (lower h x) = lower h (map f x) :=
  map_eq _ _ _ rfl fun a ha i => by
    change JetRing.lower h ((map f x).coord _ _) = _
    erw [coord_of_map f x a _ rfl]
    exact JetRing.lower_map h _ _

end

variable [ZeroCast S p] [PerfectRing S p] [ZeroCast T p] [PerfectRing T p]

@[simp] lemma map_id (x : LatFr p n l S) : map (RingHom.id _) x = x := by
  refine map_eq _ _ _ (Lat.map_id _) fun a h i => ?_
  rw [JetRing.map_id, RingHom.id_apply]
  apply congrArg (fun t => x.coord t i)
  exact Subtype.ext (funext fun _ => by simp)

lemma map_comp (g : S →+* T) (f : R →+* S) (x : LatFr p n l R) :
    map (g.comp f) x = map g (map f x) := by
  refine map_eq _ _ _ (Lat.map_comp ..) fun a h i => ?_
  let b : (map f x).lat.sub := x.lat.baseMap f a
  rw [coord_of_map g _ b, coord_of_map f x a b rfl, JetRing.map_comp]
  · rfl
  · funext
    simp [b, Ghost.map_comp]

end LatFr
end OAI.NumberTheory.Langlands.LatticeModifications
