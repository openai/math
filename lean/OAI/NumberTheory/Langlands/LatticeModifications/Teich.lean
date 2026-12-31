module

public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.Space
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import OAI.NumberTheory.Langlands.AG.Subsp.Subspace

/-!
# Teichmüller chart on jets centered at identity
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

namespace Teich

abbrev Index (n : ℕ) (E : Type) (l : ℕ) :=
  E × Fin n × Fin n × Fin l

variable {n : ℕ} {E : Type} {l : ℕ}
    {R S : Type} [CommRing R] [CommRing S]

def pad (x : Index n E l → R) (e : E) (i j : Fin n) (d : ℕ) : R :=
  if h : d < l then x (e,i,j,⟨d,h⟩) else 0

lemma pad_map (f : R →+* S) (x : Index n E l → R) (e : E) (i j : Fin n) (d : ℕ) :
    pad (f ∘ x) e i j d = f (pad x e i j d) := by
  unfold pad; split
  · rfl
  · simp

def matrix (x : Index n E l → R) (e : E) : Matrix (Fin n) (Fin n) R :=
  1 + Matrix.of fun i j => pad x e i j 0

lemma matrix_map (f : R →+* S) (x : Index n E l → R) (e : E) :
    matrix (f ∘ x) e = f.mapMatrix (matrix x e) := by
  unfold matrix
  rw [map_add, map_one]
  congr 1
  exact Matrix.ext fun i j => pad_map ..


def Valid (x : Index n E l → R) : Prop := ∀ e, IsUnit (matrix x e)

lemma Valid.map {x : Index n E l → R} (h : Valid x) (f : R →+* S) : Valid (f ∘ x) := by
  intro e
  rw [matrix_map]
  exact (h e).map _

@[simp] lemma pad_zero (e : E) (i j : Fin n) (d : ℕ) :
    pad (0 : Index n E l → R) e i j d = 0 := by simp [pad]

lemma valid_zero : Valid (0 : Index n E l → R) := by
  intro e
  convert isUnit_one (M := Matrix (Fin n) (Fin n) R)
  ext; simp [matrix]

variable (p : ℕ) [Fact p.Prime]

def value (x : Index n E l → R) (e : E) : Matrix (Fin n) (Fin n) (WittVector p R) :=
  1 + Matrix.of fun i j => WittVector.mk p fun d => pad x e i j d ^ p^d

lemma value_map (f : R →+* S) (x : Index n E l → R) (e : E) :
    value p (f ∘ x) e = (WittVector.map f).mapMatrix (value p x e) := by
  unfold value
  rw [map_add, map_one]
  congr 1
  ext i j d
  change _ = (WittVector.map f _).coeff d
  simp [pad_map]



lemma residue_value (x : Index n E l → R) (e : E) :
    WittVector.constantCoeff.mapMatrix (value p x e) = matrix x e := by
  unfold value matrix
  rw [map_add, map_one]
  congr 1
  ext i j
  change pad x e i j 0 ^ p^0 = _
  simp

section
variable [ZeroCast R p]

lemma isUnit_value (x : Index n E l → R) (e : E) :
    IsUnit (value p x e) ↔ IsUnit (matrix x e) := by
  rw [← residue_value p, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det, WittVector.isUnit_iff_coeff_zero]
  rfl

def gauge {x : Index n E l → R} (h : Valid x) : Gauge n E (WittVector p R) :=
  fun e => ((isUnit_value ..).mpr (h e)).unit

lemma gauge_map [ZeroCast S p] {x : Index n E l → R} (h : Valid x) (f : R →+* S) :
    gauge p (h.map f) = Gauge.map (WittVector.map f) (gauge p h) :=
  funext fun _ => Units.ext (value_map ..)

lemma gauge_zero :
    gauge p (valid_zero (n := n) (E := E) (l := l) (R := R)) = 1 := by
  refine funext fun e => Units.ext ?_
  change value p 0 e = 1
  unfold value
  rw [add_eq_left]
  ext i j d
  simp [zero_pow (pow_ne_zero d (Fact.out (p := p.Prime)).ne_zero)]

end


end Teich

namespace Teich

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] (n : ℕ) (E : Type) (l : ℕ)

def openSub : Subsp (AffSpace (pt k) (Index n E l)) where
  mem x := Valid x.2
  map φ _ h := h.map φ.hom.toRingHom

abbrev basic : Space k := (openSub k n E l).space

def origin : pt k ⟶ basic k n E l where
  app x := ⟨(x,0), valid_zero⟩
  naturality φ _ := Subtype.ext (Prod.ext rfl (funext fun _ => (map_zero φ.hom).symm))

variable [ZeroCast k p]

def emit (m : ℕ∞) : basic k n E l ⟶ jet p k n E m where
  app x := Gauge.trunc m (gauge p x.property)
  naturality φ x := by
    change Gauge.trunc m (gauge p (Valid.map x.property φ.hom.toRingHom)) = _
    rw [gauge_map, Gauge.trunc_map]
    rfl

end Teich

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) (E : Type) (l : ℕ)

abbrev teich : Space k := (Teich.basic k n E l).perfection p

def teich.emit (m : ℕ∞) : teich p k n E l ⟶ (jet p k n E m).perfection p :=
  (Teich.emit ..).perfection p

end OAI.NumberTheory.Langlands.LatticeModifications
