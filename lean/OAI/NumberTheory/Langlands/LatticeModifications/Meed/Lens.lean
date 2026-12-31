module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Blur
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action

/-! # Families with (possibly weak) Frobenius -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG Space _root_.OAI.NumberTheory.Langlands.Witt Hasse CategoryTheory

variable {p n : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X : Space k} {G : GD X} {s : GhostSystem p G n}

/-- Frobenius on the object atlas. Negative presentation. -/
structure Lens (p : ℕ) [Fact p.Prime] [ZeroCast k p] (X : Space k) (n : ℕ) where
  mat {A : CommAlgCat.{0} k} [PerfectRing A p] : X A → MatUnit n (Ghost p A)
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (f : A ⟶ B) (x : X A) :
    matMap f.hom.toRingHom (mat x) = mat (X.map f x)

namespace Lens
variable (F : Lens p X n) (M : s.Lat)
  {A : CommAlgCat.{0} k} [PerfectRing A p]

/-- Forward Frobenius of M (on objects). -/
def next (x : X A) := ahead (F.mat x) (M.atPt x)

/-- Bounded position, with bound u. -/
def Bounded (u : ℕ) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A),
    Within u (M.atPt x) (F.next M x)

variable (s) in
def defect (a : G.arr A) :=
  turn (s.mat a) (F.mat (G.src.app a)) * (F.mat (G.tgt.app a))⁻¹

/-- Weak equivariance: the left defect is a fleck on each lattice
of negative iterates 0 through D. (In particular strict works.) -/
def Calm (D : ℕ) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (a : G.arr A),
    Blur (F.mat (G.tgt.app a)) (M.atPt (G.tgt.app a)) D (F.defect s a)

lemma calm_of_fine {D u : ℕ} (h : F.Bounded M u)
    (fine : ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (a : G.arr A),
      ∀ v ∈ (M.atPt (G.tgt.app a)).sub, MatUnit.aut (F.defect s a) v - v ∈
        (shrinkBy ↑(2*(D*u)+1) (M.atPt (G.tgt.app a))).sub) :
    F.Calm M D :=
  fun _ _ a => blur_of_fine (h _) (fine a)

variable (D : ℕ)

def test (x : X A) := pair (F.mat x) (M.atPt x) D

structure Margin (b : ℕ) : Prop where
  pos : 0 < b
  point {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) : (F.test M D x).Margin b

lemma margin_of_bound (b u : ℕ) (h : F.Bounded M u) (hb : D*u + 2 ≤ b) :
    F.Margin M D b := ⟨by omega, fun x => reach_margin (h x) _ _ hb⟩

variable {b : ℕ}

def locus (σ : Sig b n) : Set X.Pt :=
  {t | ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : ZeroCast K p) (_ : PerfectRing K p)
    (x : X (CommAlgCat.of k K)), (F.test M D x).HasSig σ ∧ point x ⊥ = t}

/-- Discard the strictly higher signatures. -/
def stage (σ : Sig b n) : Set X.Pt :=
  ⋃ τ : Sig b n, ⋃ (_ : ¬σ < τ), F.locus M D τ

variable {F M D}

/-- Forward Frobenius gives equivariant lattices under Calm. -/
def image (h : F.Calm M D) : s.Lat where
  atPt := F.next M
  map f x := by rw [next, map_ahead, F.map, M.map]; rfl
  act a := by
    rw [next, next, ahead_turn, M.act]
    simpa only [defect, inv_mul_cancel_right] using (h a).ahead_eq

lemma near {u : ℕ} (h : F.Calm M D) (bd : F.Bounded M u) : M.Near (image h) :=
  ⟨u, bd⟩

end Lens
end OAI.NumberTheory.Langlands.LatticeModifications.Meed
