module

public import OAI.NumberTheory.Langlands.MGL.MatrixGroupBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.WallSocket

/-!
# Geometric input to the Hasse device

One or many lattices (wires); Laurent gauge transition relative to
an inverse Frobenius and permutation. With `D=1`, iterate until the
permutation disappears; the transition on each wire can then be
used to drive a Hasse action. Later we track its price as an equivariant
Picard class, unchanged (after summing wires) under iteration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt Cable

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y} {f : Y ⟶ X}
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {D : ℕ}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

/-- Relation of the permuted forward Frobenius iterate
to the local frame (see `Gauge.back` for conventions). -/
structure Cable (p : ℕ) [Fact p.Prime] [ZeroCast k p]
    (G : GD X) (n : ℕ) (E : Type) (σ : Equiv.Perm E) (D : ℕ) where
  socket : Socket p G n E
  pass : Pass socket (socket.back σ D)

namespace Cable

variable (c : Cable p G n E σ D) {i j : ℕ} {a : Socket p G n E}

abbrev T (x : X A) := c.pass.T x

abbrev wire (g : G.arr A) := c.socket.wire g

abbrev Narrow := c.pass.Narrow

lemma act (g : G.arr A) :
    c.wire g * c.T (G.src.app g) = c.T (G.tgt.app g) * Gauge.back σ D (c.wire g) :=
  c.pass.act g

def pull (u : GD.Map H G f) : Cable p H n E σ D where
  socket := c.socket.pull u
  pass := c.pass.pull u

lemma narrow_pull (h : c.Narrow i) (u : GD.Map H G f) : (c.pull u).Narrow i := h.pull u

/-- Move the frame. -/
def place (v : Pass c.socket a) : Cable p G n E σ D where
  socket := a
  pass := (v.symm.comp c.pass).comp (v.back σ D)

lemma narrow_place {v : Pass c.socket a} (h : c.Narrow i) (h' : v.Narrow j) :
    (c.place v).Narrow (j+i+j) :=
  (h'.symm.comp h).comp (h'.back σ D)

lemma T_place (v : Pass c.socket a) (x : X A) :
    (c.place v).T x = (v.T x)⁻¹ * c.T x * Gauge.back σ D (v.T x) := rfl

section Roll

variable (c : Cable p G n E σ 1)

lemma Socket.back_roll_zero (a : Socket p G n E) (σ : Equiv.Perm E) :
    a = a.back (σ^0) 0 := by
  rw [pow_zero]
  exact Socket.ext fun _ => (Gauge.back_zero _).symm

lemma Socket.back_roll_succ (a : Socket p G n E) (σ : Equiv.Perm E) (m : ℕ) :
    (a.back (σ^m) m).back σ 1 = a.back (σ^(m+1)) (m+1) := by
  rw [pow_succ, add_comm m]
  exact Socket.ext fun _ => Gauge.back_back ..

def rollPass : (m : ℕ) → Pass c.socket (c.socket.back (σ^m) m)
  | 0 => (.cast (.refl c.socket) rfl (Socket.back_roll_zero ..))
  | m+1 => (c.pass.comp ((rollPass m).back σ 1)).cast rfl (Socket.back_roll_succ ..)

/-- Iterate. -/
def roll (m : ℕ) : Cable p G n E (σ^m) m where
  socket := c.socket
  pass := c.rollPass m

lemma T_roll_zero (x : X A) : (c.roll 0).T x = 1 := rfl

lemma T_roll_succ (m : ℕ) (x : X A) :
    (c.roll (m+1)).T x = c.T x * Gauge.back σ 1 ((c.roll m).T x) := rfl

lemma narrow_roll (h : c.Narrow i) (m : ℕ) : (c.roll m).Narrow (m*i) := by
  induction m with
  | zero =>
    intro A inst x
    rw [zero_mul, Nat.cast_zero]
    exact Gauge.one_bounded
  | succ m ih =>
    intro A inst x
    rw [add_mul, one_mul, add_comm (m*i), Nat.cast_add]
    exact (h x).mul ((ih x).back σ 1)

end Roll


instance : One (Socket p G n E) where
  one := {
    wire := fun _ => 1
    map := fun _ _ => map_one _
    comp := fun _ _ _ => (one_mul _).symm
    integral := fun _ => Gauge.one_bounded }

lemma Socket.back_one : (1 : Socket p G n E).back σ D = 1 :=
  Socket.ext fun _ => map_one _

instance : One (Cable p G n E σ D) where
  one := {
    socket := 1
    pass := (.cast (.refl 1) rfl Socket.back_one.symm) }

lemma narrow_one : (1 : Cable p G n E σ D).Narrow 0 := by
  intro A inst x
  rw [Nat.cast_zero]
  exact Gauge.one_bounded

end Cable

namespace Gauge

variable {R S : Type} [CommRing R] [CommRing S]

def contra : Gauge n E R ≃* Gauge n E R where
  toFun x e := MGL.contragredient (x e)
  invFun x e := MGL.contragredient (x e)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := funext fun e => map_mul MGL.contragredient (x e) (y e)

lemma map_contra (φ : R →+* S) (x : Gauge n E R) :
    map φ (contra x) = contra (map φ x) := rfl

lemma Bounded.contra [ZeroCast R p] [PerfectRing R p] {x : Gauge n E (Laurent p R)}
    {i} (h : x.Bounded i) : (contra x).Bounded i :=
  ⟨fun e i j => h.2 e j i, fun e i j => h.1 e j i⟩

end Gauge

namespace Cable

variable {a b : Socket p G n E} {i : ℕ}

def Socket.dual (a : Socket p G n E) : Socket p G n E where
  wire g := Gauge.contra (a.wire g)
  map _ _ := by rw [Gauge.map_contra, a.map]
  comp _ _ _ := by rw [a.comp, map_mul]
  integral _ := (a.integral _).contra

def Pass.dual (v : Pass a b) : Pass a.dual b.dual where
  T x := Gauge.contra (v.T x)
  map _ _ := by rw [Gauge.map_contra, v.map]
  act g := by simpa only [map_mul] using! congrArg Gauge.contra (v.act g)

lemma Pass.Narrow.dual {v : Pass a b} (h : v.Narrow i) : v.dual.Narrow i :=
  fun _ _ x => (h x).contra

def dual (c : Cable p G n E σ D) : Cable p G n E σ D where
  socket := c.socket.dual
  pass := c.pass.dual

lemma narrow_dual (c : Cable p G n E σ D) (h : c.Narrow i) : c.dual.Narrow i := h.dual

end Cable
end OAI.NumberTheory.Langlands.LatticeModifications
