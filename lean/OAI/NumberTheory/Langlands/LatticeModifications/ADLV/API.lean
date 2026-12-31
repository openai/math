module

public import OAI.NumberTheory.Langlands.Witt.Laurent.Order
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsGauge
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ADLV

open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {n p : ℕ} [Fact p.Prime] {V k R S : Type}
variable [Field k] [PerfectRing k p] [ZeroCast k p]
variable [CommRing R] [PerfectRing R p] [ZeroCast R p]
variable [CommRing S] [PerfectRing S p] [ZeroCast S p]

/-- Finite graph: one directed edge per vertex, labelled by weight and Frobenius power. -/
structure Diagram (V : Type) where
  s : Equiv.Perm V
  weight : V → ℤ
  twist : V → ℕ

structure Diagram.Sound (D : Diagram V) : Prop where
  small (v : V) : |D.weight v| ≤ 1
  active (v : V) : ∃ i : ℕ, D.weight ((D.s ^ i) v) ≠ 0
  positive (v : V) : ∃ i : ℕ, D.twist ((D.s ^ i) v) ≠ 0

abbrev Mat (n p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] :=
  Matrix (Fin n) (Fin n) (Laurent p R)
abbrev GroupMat (n p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] := (Mat n p R)ˣ
abbrev Frames (n p : ℕ) [Fact p.Prime] (V R : Type) [CommRing R] :=
  Gauge n V (Laurent p R)

/-- Upper bound on poles. -/
def Size (m : ℤ) (A : Mat n p R) : Prop := ∀ i j, (A i j).Fil (-m)

def Bound (m : ℤ) (g : GroupMat n p R) : Prop :=
  Size m g.val ∧ Size m (g⁻¹).val

def degree (g : GroupMat n p R) : ℤ :=
  g.val.det.ord.untopD 0

structure Step (w : ℤ) (g h : GroupMat n p R) : Prop where
  forward : 0 ≤ w → Size 0 (g⁻¹ * h).val
  backward : w ≤ 0 → Size 0 (h⁻¹ * g).val
  degree_diff : degree h - degree g = w

/-- Entrywise change of coefficients. -/
def gmap (f : Laurent p R →+* Laurent p S) :
    GroupMat n p R →* GroupMat n p S :=
  Units.map f.mapMatrix.toMonoidHom

/-- Power of Frobenius. -/
def frob (a : ℕ) : Laurent p R →+* Laurent p R :=
  (Laurent.frob ^ a).toRingHom

structure Good (D : Diagram V) (b : ℤ) (x : Frames n p V R) : Prop where
  bound : ∀ v, Bound b (x v)
  step (v) : Step (D.weight v) (gmap (frob (D.twist v)) (x v)) (x (D.s v))

/-- Coefficient ring witnessing connections: two specializations. -/
structure Window (k R : Type) [Field k] [CommRing R] where
  base : k →+* R
  left : R →+* k
  right : R →+* k
  left_base (x) : left (base x) = x
  right_base (x) : right (base x) = x
  t : R
  left_t : left t = 0
  right_t : right t = 1

/-- Connectivity with control on all frames in a chain. -/
inductive Reach (D : Diagram V) (w : Window k R) (b : ℤ) :
    Frames n p V k → Frames n p V k → Prop
  | gauge {x y} (hx : Good D b x) (h : ∀ v, Bound 0 ((x v)⁻¹ * y v)) :
      Reach D w b x y
  | path (x : Frames n p V R) (hx : Good D b x) :
      Reach D w b (Gauge.map (Laurent.map w.left) x) (Gauge.map (Laurent.map w.right) x)
  | symm {x y} : Reach D w b x y → Reach D w b y x
  | trans {x y z} : Reach D w b x y → Reach D w b y z → Reach D w b x z

class Connectivity : Prop where
  connects (n : ℕ) [NeZero n] (m : ℤ) : ∃ b, m ≤ b ∧
    ∀ {p : ℕ} [Fact p.Prime] {V : Type} [Finite V] {D : Diagram V}, D.Sound →
    ∀ {k R : Type}
      [Field k] [PerfectRing k p] [ZeroCast k p] [IsAlgClosed k]
      [CommRing R] [PerfectRing R p] [ZeroCast R p] [IsDomain R]
      (w : Window k R) {x y : Frames n p V k},
      Good D m x → Good D m y →
      (∀ v, degree (x v) = degree (y v)) → Reach D w b x y

end OAI.NumberTheory.Langlands.LatticeModifications.ADLV
