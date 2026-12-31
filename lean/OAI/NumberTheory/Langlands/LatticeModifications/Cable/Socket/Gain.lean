module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Jump
public import OAI.NumberTheory.Langlands.LatticeModifications.WallSocket
public import OAI.NumberTheory.Langlands.AG.GD.FiberChar
import Mathlib.Tactic.Group

/-!
# Gaining a line

The modification specified by a varying residue line (in one wire)
in a socket. A choice of basis for the residue space adapted to that
line gives another socket and a `Pass` to it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cable.Socket

open AG _root_.OAI.NumberTheory.Langlands.Witt CategoryTheory

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {X : Space k} {G : GD X}
  {n : ℕ} {E : Type} {A : CommAlgCat.{0} k} [PerfectRing A p]

/-- Change of frame `T` defining a new socket, i.e. with integral new wires. -/
structure Tilt (a : Socket p G n E) where
  T {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) : Gauge n E (Laurent p A)
  map {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
    (φ : A ⟶ B) (x : X A) :
    Gauge.map (Laurent.map φ.hom.toRingHom) (T x) = T (X.map φ x)
  fil {A : CommAlgCat.{0} k} [PerfectRing A p] (g : G.arr A) :
    (Gauge.matrix ((T (G.tgt.app g))⁻¹ * a.wire g * T (G.src.app g))).Fil 0

namespace Tilt

variable {a : Socket p G n E} (v : Tilt a)

def spin (g : G.arr A) : Gauge n E (Laurent p A) :=
  (v.T (G.tgt.app g))⁻¹ * a.wire g * v.T (G.src.app g)

lemma spin_comp (g h : G.arr A) (e) :
    v.spin (G.comp g h e) = v.spin h * v.spin g := by
  rw [spin, spin, spin, a.comp, G.src_comp, G.tgt_comp, e]
  group

lemma spin_id (x : X A) : v.spin (G.id.app x) = 1 := by
  have h := v.spin_comp (G.id.app x) (G.id.app x) (by simp)
  rw [G.id_comp] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

lemma spin_inv (g : G.arr A) : v.spin (G.inv.app g) = (v.spin g)⁻¹ := by
  have h := v.spin_comp g (G.inv.app g) (by simp)
  rw [G.comp_inv, spin_id] at h
  exact mul_right_cancel (h.symm.trans (inv_mul_cancel _).symm)

def socket : Socket p G n E where
  wire := v.spin
  comp := v.spin_comp
  map φ g := by
    rw [spin, map_mul, map_mul, map_inv, v.map, v.map, a.map, spin,
      G.src.naturality, G.tgt.naturality]
  integral g := by
    unfold Gauge.Bounded
    rw [neg_zero, ← spin_inv]
    exact ⟨v.fil g, v.fil _⟩

def pass : Pass a v.socket where
  T := v.T
  map := v.map
  act g := by
    change _ = _ * v.spin g
    rw [spin]
    group

end Tilt

structure Gain (a : Socket p G n E) (e : E) (j : Fin n) where
  B {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) : Gauge n E A
  map {A C : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing C p]
    (φ : A ⟶ C) (x : X A) :
    Gauge.map φ.hom.toRingHom (B x) = B (X.map φ x)
  c : G.Char
  law {A : CommAlgCat.{0} k} [PerfectRing A p] (g : G.arr A)
    (u : Gauge n E (WittVector p A)) (hu : Gauge.laurent u = a.wire g) (i : Fin n) :
    Gauge.matrix (Gauge.map WittVector.constantCoeff u * B (G.src.app g)) e i j =
      Gauge.matrix (B (G.tgt.app g)) e i j * c.fn g

namespace Gain

variable {a : Socket p G n E} {e : E} {j : Fin n} (w : Gain a e j)

def normalize : Tilt a where
  T x := Gauge.laurent (Gauge.teichLift p (w.B x))
  map φ x := by rw [← Gauge.laurent_map, Gauge.map_teichLift, w.map]
  fil g := by
    exact (((Gauge.bounded_laurent _).inv.mul (a.integral g)).mul
      (Gauge.bounded_laurent _)).1

lemma exists_column (g : G.arr A) :
    ∃ u, Gauge.laurent u = w.normalize.socket.wire g ∧
      Gauge.pegColumn p e j u (w.c.fn g) := by
  obtain ⟨v, hv⟩ := Gauge.bounded_zero_iff.mp (a.integral g)
  refine ⟨_, ?_, Gauge.pegColumn_teich _ _ _ _ _ _ _ (w.law g v hv)⟩
  rw [map_mul, map_mul, map_inv, hv]
  rfl

def raise : Tilt w.normalize.socket where
  T _ := Gauge.bias p _ (Gauge.bump e j)
  map φ _ := Gauge.map_bias ..
  fil g := by
    obtain ⟨u, hu, h⟩ := w.exists_column g
    rw [← hu]
    exact Gauge.pegColumn_integral _ _ _ h

def socket : Socket p G n E := w.raise.socket

def pass : Pass a w.socket :=
  w.normalize.pass.comp w.raise.pass

lemma T (x : X A) : w.pass.T x = Gauge.jump p e j (w.B x) := rfl

lemma narrow : w.pass.Narrow 1 :=
  fun _ _ _ => Gauge.bounded_jump ..

lemma row (g : G.arr A) (v : Gauge n E (WittVector p A))
    (hv : Gauge.laurent v = w.socket.wire g) (i) :
    (Gauge.matrix v e j i).coeff 0 = if i = j then w.c.fn g else 0 := by
  obtain ⟨u, hu, h⟩ := w.exists_column g
  exact Gauge.pegColumn_row _ _ _ h (by rw [hv, hu]; rfl) i

end Gain
end OAI.NumberTheory.Langlands.LatticeModifications.Cable.Socket
