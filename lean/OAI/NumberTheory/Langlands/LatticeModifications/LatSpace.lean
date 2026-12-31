module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Basic
public import OAI.NumberTheory.Langlands.AG.OnPerfect

/-!
# The space of lattices

On a perfect test algebra we take the rigidified lattices of
`Lat.Basic`, then extend to general tests and sheafify. We will
see that this has not changed the points on perfect tests.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}

variable (p k n) in
def Lat.onPerfect : OnPerfect p k where
  obj A _ := Lat p n A
  map φ := Lat.map φ.hom.toRingHom
  map_id := Lat.map_id
  map_comp φ ψ := Lat.map_comp ψ.hom.toRingHom φ.hom.toRingHom

variable (p k n) in
/-- Lattice space, one factor. -/
def lat : Space k := (Lat.onPerfect p k n).space

instance : Zariski (lat p k n) := inferInstanceAs (Zariski (Lat.onPerfect p k n).space)

/-- The point represented by a lattice over a perfect test. -/
def Lat.pt [PerfectRing A p] (L : Lat p n A) : lat p k n A :=
  (Lat.onPerfect p k n).point (A := A) L

lemma Lat.pt_map [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (L : Lat p n A) :
    Lat.pt (L.map φ.hom.toRingHom) = (lat p k n).map φ L.pt :=
  (Lat.onPerfect p k n).point_map φ L

variable (p n E) in
/-- Tuple of lattices. -/
abbrev Lats (R : Type) [CommRing R] := E → Lat p n R

section
variable {R S : Type} [CommRing R] [CommRing S] [ZeroCast S p] [PerfectRing S p]

def Lats.map (f : R →+* S) (x : Lats p n E R) : Lats p n E S :=
  fun i => (x i).map f

@[simp] lemma Lats.map_apply (f : R →+* S) (x : Lats p n E R) (i : E) :
    x.map f i = (x i).map f := rfl

end

variable (p k n E) in
/-- Lattice space for multiple factors. Usually `E` is finite. -/
abbrev latSpace : Space k := pi fun _ : E => lat p k n

def Lats.pt [PerfectRing A p] (x : Lats p n E A) : latSpace p k n E A :=
  fun i => (x i).pt

@[simp] lemma Lats.pt_apply [PerfectRing A p] (x : Lats p n E A) (i : E) :
    x.pt i = (x i).pt := rfl

lemma Lats.pt_map [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (x : Lats p n E A) :
    (x.map φ.hom.toRingHom).pt = (latSpace p k n E).map φ x.pt :=
  funext fun _ => Lat.pt_map φ _

end OAI.NumberTheory.Langlands.LatticeModifications
