module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatGauge
public import OAI.NumberTheory.Langlands.AG.GD.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Distance

/-!
# Equivariant ghost local systems

Use perfect tests only. Under `PerfectLocal` this suffices to build maps
and QC data.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open CategoryTheory _root_.OAI.NumberTheory.Langlands.Witt AG

variable {k : Type} [CommRing k] {X Y : Space k}

/-- Ghost transition matrices on a groupoid, on perfect tests. -/
structure GhostSystem (p : ℕ) [Fact p.Prime] [ZeroCast k p] (G : GD X) (n : ℕ) where
  mat {A : CommAlgCat.{0} k} [PerfectRing A p] : G.arr A → MatUnit n (Ghost p A)
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (a : G.arr A) :
    mat (G.arr.map φ a) =
      MatUnit.map (Ghost.map φ.hom.toRingHom) (mat a)
  comp {A : CommAlgCat.{0} k} [PerfectRing A p] (a b : G.arr A) (h) :
    mat (G.comp a b h) = mat b * mat a

namespace GhostSystem
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p]
    {G : GD X} {H : GD Y} {n : ℕ} (s : GhostSystem p G n)
    {A : CommAlgCat.{0} k} [PerfectRing A p]

lemma mat_id (x : X A) : s.mat (G.id.app x) = 1 := by
  have h := s.comp (G.id.app x) (G.id.app x) (by simp)
  simpa using h.symm

lemma mat_inv (a : G.arr A) : s.mat (G.inv.app a) = (s.mat a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← s.comp _ _ (by simp),G.comp_inv,s.mat_id])

def pull {f : Y ⟶ X} (u : H.Map G f) : GhostSystem p H n where
  mat a := s.mat (u.arr.app a)
  map φ a := by rw [u.arr.naturality,s.map]
  comp _ _ _ := by rw [u.comp,s.comp]

def trivial (p : ℕ) [Fact p.Prime] [ZeroCast k p] (G : GD X) (n : ℕ) :
    GhostSystem p G n where
  mat _ := 1
  map _ _ := (map_one _).symm
  comp _ _ _ := (mul_one _).symm

/-- An equivariant lattice for this system. -/
structure Lat where
  atPt {A : CommAlgCat.{0} k} [PerfectRing A p] : X A → _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lat p n A
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) (x : X A) : (atPt x).map φ.hom.toRingHom = atPt (X.map φ x)
  act {A : CommAlgCat.{0} k} [PerfectRing A p] (a : G.arr A) :
    _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lat.gauge (s.mat a) (atPt (G.src.app a)) = atPt (G.tgt.app a)

namespace Lat
variable {s} {L M N : s.Lat}

@[ext] lemma ext
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A), L.atPt x = M.atPt x) :
    L = M := by
  cases L; cases M
  congr
  funext A _ x
  exact h x

def pull {f : Y ⟶ X} (L : s.Lat) (u : H.Map G f) : (s.pull u).Lat where
  atPt y := L.atPt (f.app y)
  map _ _ := by rw [L.map, f.naturality]
  act a := by
    rw [← u.src, ← u.tgt]
    exact L.act _

instance : PartialOrder s.Lat where
  le L M := ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A), L.atPt x ≤ M.atPt x
  le_refl _ _ _ _ := le_rfl
  le_trans _ _ _ h h' _ _ x := le_trans (h x) (h' x)
  le_antisymm _ _ h h' := ext fun _ _ x => le_antisymm (h x) (h' x)

def shrink (i : ℤ) (L : s.Lat) : s.Lat where
  atPt x := shrinkBy i (L.atPt x)
  map _ _ := by rw [Lat.map_shrink,L.map]
  act _ := by rw [(Lat.shrinkHom_gauge _).shrink,L.act]

@[simp] lemma shrink_zero (L : s.Lat) : L.shrink 0 = L :=
  ext fun _ _ _ => shrinkBy_zero _

lemma shrink_add (i j : ℤ) (L : s.Lat) : L.shrink (i+j) = (L.shrink j).shrink i :=
  ext fun _ _ _ => shrinkBy_add ..

/-- Bounded distance. -/
def Near (L M : s.Lat) : Prop :=
  ∃ d, ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A), Within d (L.atPt x) (M.atPt x)

@[refl] lemma Near.refl (L : s.Lat) : L.Near L := ⟨0,fun _ _ _ => Within.refl ..⟩

@[symm] lemma Near.symm : L.Near M → M.Near L
  | ⟨d,h⟩ => ⟨d,fun _ _ x => (h x).symm⟩

lemma Near.trans : L.Near M → M.Near N → L.Near N
  | ⟨d,h⟩, ⟨e,h'⟩ => ⟨d+e,fun _ _ x => (h x).trans (h' x)⟩

lemma Near.pull {f : Y ⟶ X} (u : H.Map G f) : L.Near M → (L.pull u).Near (M.pull u)
  | ⟨d,h⟩ => ⟨d,fun _ _ y => h (f.app y)⟩

lemma near_shrink (i : ℤ) (L : s.Lat) : L.Near (L.shrink i) :=
  ⟨i.natAbs,fun _ _ x => (Within.shrink_self i (L.atPt x)).symm⟩

def Down (r : ℕ) (L M : s.Lat) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A),
    _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lat.Down r (L.atPt x) (M.atPt x)

lemma Down.le {r} (h : Down r L M) : M ≤ L := fun _ _ x => (h x).le
lemma Down.pull {r} (h : Down r L M) {f : Y ⟶ X} (u : H.Map G f) :
    Down r (L.pull u) (M.pull u) := fun _ _ y => h (f.app y)
lemma Down.near {r} (h : Down r L M) : L.Near M :=
  ⟨1,fun _ _ x => (h x).within⟩

end Lat
end GhostSystem
end OAI.NumberTheory.Langlands.LatticeModifications
