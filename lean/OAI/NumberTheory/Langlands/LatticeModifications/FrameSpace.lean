module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatFr.Point
public import OAI.NumberTheory.Langlands.LatticeModifications.LatSpace
public import OAI.NumberTheory.Langlands.AG.OnPerfect.OnPerfectMap

/-! # Space of frames of lattices -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}
variable {l m : ℕ∞} {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

variable (p k n l) in
def LatFr.onPerfect : OnPerfect p k where
  obj A _ := LatFr p n l A
  map φ := LatFr.map φ.hom.toRingHom
  map_id := LatFr.map_id
  map_comp φ ψ := LatFr.map_comp ψ.hom.toRingHom φ.hom.toRingHom

variable (p k n l) in
/-- Space of lattice frames, single factor. -/
def oneFrame : Space k := (LatFr.onPerfect p k n l).space

instance : Zariski (oneFrame p k n l) :=
  inferInstanceAs (Zariski (LatFr.onPerfect p k n l).space)

def LatFr.pt [PerfectRing A p] (x : LatFr p n l A) : oneFrame p k n l A :=
  (LatFr.onPerfect p k n l).point (A := A) x

lemma LatFr.pt_map [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : LatFr p n l A) :
    (x.map φ.hom.toRingHom).pt = (oneFrame p k n l).map φ x.pt :=
  (LatFr.onPerfect p k n l).point_map φ x

namespace oneFrame

variable (p k n l) in
def projRaw : LatFr.onPerfect p k n l ⟶ Lat.onPerfect p k n :=
  ⟨LatFr.lat, fun _ _ => rfl⟩

variable (p k n l) in
/-- Forget frame. -/
def proj : oneFrame p k n l ⟶ lat p k n := (projRaw p k n l).onSpace

@[simp] lemma proj_pt [PerfectRing A p] (x : LatFr p n l A) :
    (proj p k n l).app x.pt = x.lat.pt :=
  (projRaw p k n l).onSpace_point (A := A) x

variable (p k n) in
def lowerRaw (h : l ≤ m) : LatFr.onPerfect p k n m ⟶ LatFr.onPerfect p k n l :=
  ⟨LatFr.lower h, fun _ _ => (LatFr.map_lower _ h _).symm⟩

variable (p k n) in
def lower (h : l ≤ m) : oneFrame p k n m ⟶ oneFrame p k n l :=
  (lowerRaw p k n h).onSpace

@[simp] lemma lower_pt [PerfectRing A p] (h : l ≤ m) (x : LatFr p n m A) :
    (lower p k n h).app x.pt = (x.lower h).pt :=
  (lowerRaw p k n h).onSpace_point (A := A) x

lemma hom_ext {Y : Space k} [ZariskiSep Y] {f g : oneFrame p k n l ⟶ Y}
    (h : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : LatFr p n l A),
      f.app x.pt = g.app x.pt) : f = g :=
  (LatFr.onPerfect p k n l).hom_ext h

@[reassoc (attr := simp)] lemma lower_proj (h : l ≤ m) :
    lower p k n h ≫ proj p k n l = proj p k n m :=
  hom_ext fun _ _ _ => by simp

@[simp] lemma lower_refl : lower p k n (le_refl l) = 𝟙 _ :=
  hom_ext fun _ _ _ => by simp

@[reassoc (attr := simp)] lemma lower_lower {d : ℕ∞} (h : m ≤ d) (g : l ≤ m) :
    lower p k n h ≫ lower p k n g = lower p k n (g.trans h) :=
  hom_ext fun _ _ _ => by simp [LatFr.lower_lower]

end oneFrame

variable (p n E l) in
abbrev Frames (R : Type) [CommRing R] := E → LatFr p n l R

def Frames.lat (x : Frames p n E l R) : Lats p n E R := fun i => (x i).lat
def Frames.lower (h : l ≤ m) (x : Frames p n E m R) : Frames p n E l R :=
  fun i => (x i).lower h
def Frames.map [ZeroCast S p] [PerfectRing S p] (f : R →+* S) (x : Frames p n E l R) :
    Frames p n E l S :=
  fun i => (x i).map f

variable (p k n E l) in
/-- Frame space for lattice tuples. -/
abbrev frame : Space k := pi fun _ : E => oneFrame p k n l

def Frames.pt [PerfectRing A p] (x : Frames p n E l A) : frame p k n E l A :=
  fun i => (x i).pt

@[simp] lemma Frames.pt_apply [PerfectRing A p] (x : Frames p n E l A) (i : E) :
    x.pt i = (x i).pt := rfl

lemma Frames.pt_map [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : Frames p n E l A) :
    (x.map φ.hom.toRingHom).pt = (frame p k n E l).map φ x.pt :=
  funext fun _ => LatFr.pt_map φ _

namespace frame

variable (p k n E l) in
def proj : frame p k n E l ⟶ latSpace p k n E :=
  pi.map fun _ => oneFrame.proj p k n l

lemma proj_app_apply (x : frame p k n E l A) (i : E) :
    (proj p k n E l).app x i = (oneFrame.proj p k n l).app (x i) := rfl

@[simp] lemma proj_pt [PerfectRing A p] (x : Frames p n E l A) :
    (proj p k n E l).app x.pt = x.lat.pt :=
  funext fun _ => oneFrame.proj_pt _

variable (p k n E) in
def lower (h : l ≤ m) : frame p k n E m ⟶ frame p k n E l :=
  pi.map fun _ => oneFrame.lower p k n h

lemma lower_app_apply (h : l ≤ m) (x : frame p k n E m A) (i : E) :
    (lower p k n E h).app x i = (oneFrame.lower p k n h).app (x i) := rfl

@[simp] lemma lower_pt [PerfectRing A p] (h : l ≤ m) (x : Frames p n E m A) :
    (lower p k n E h).app x.pt = (x.lower h).pt :=
  funext fun _ => oneFrame.lower_pt h _

@[reassoc (attr := simp)] lemma lower_proj (h : l ≤ m) :
    lower p k n E h ≫ proj p k n E l = proj p k n E m :=
  Space.hom_ext fun _ x => funext fun i =>
    congrArg (·.app (x i)) (oneFrame.lower_proj h)

@[simp] lemma lower_refl : lower p k n E (le_refl l) = 𝟙 _ :=
  Space.hom_ext fun _ x => funext fun i =>
    congrArg (·.app (x i)) oneFrame.lower_refl

@[reassoc (attr := simp)] lemma lower_lower {d : ℕ∞} (h : m ≤ d) (g : l ≤ m) :
    lower p k n E h ≫ lower p k n E g = lower p k n E (g.trans h) :=
  Space.hom_ext fun _ x => funext fun i =>
    congrArg (·.app (x i)) (oneFrame.lower_lower h g)

end frame
end OAI.NumberTheory.Langlands.LatticeModifications
