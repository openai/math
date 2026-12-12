module

public import OAI.NumberTheory.Transcendence.Exponential.Lift.Completion
public import OAI.NumberTheory.Transcendence.MatrixApprox.Route
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# A common Heisenberg register

For papers 3 and 4. This file: register design, raw instructions and
the Weyl laws (within a block, then globally).

We keep the workspace representative `y` (one column of coordinates
per column label) and `x` (a matrix of linear forms packed across all
row labels). Their commutator pairing is just matrix product, giving
one vector per cell.

Two parallel realizations are used:
* finite semantics modulo n. The central coordinates act by a
  representation on one pad per cell (e.g. translations, or phases).
* polynomial register. Each cell sees the central shift as a scalar.

`Layout` arranges the coordinates. Our matrices and formulas don't
need any group presentation: just the indicated pairings and
operations. Products of commands act with the **rightmost** first.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
open Matrix MatrixApprox
open scoped Kronecker

-- Instance terms for the finite state layout, with multiple matrices,
-- function spaces and products, can legitimately be large.
set_option synthInstance.maxSize 1024

/-- `V` indexes carrier coordinates, `T` the coordinates of a central
vector. Other parameters are level n, degree d, scalar shift register
size m, row/column labels, and the tag type `Pad` at each cell. -/
structure Layout where
  n : ℕ
  [pos : NeZero n]
  V : Type
  T : Type
  Row : Type
  Col : Type
  Pad : Type
  [finV : Fintype V]
  [decV : DecidableEq V]
  [finT : Fintype T]
  [decT : DecidableEq T]
  [finRow : Fintype Row]
  [decRow : DecidableEq Row]
  [finCol : Fintype Col]
  [decCol : DecidableEq Col]
  [finPad : Fintype Pad]
  [decPad : DecidableEq Pad]
  [nePad : Nonempty Pad]
  d : ℕ
  m : ℕ
  [mpos : NeZero m]

namespace Layout
attribute [instance] pos finV decV finT decT finRow decRow finCol decCol finPad decPad nePad mpos

variable (L : Layout)

abbrev Cell := L.Col × L.Row
abbrev Axis := L.Col × L.V
abbrev Lens := L.Row × L.T
abbrev Zn := ZMod L.n

abbrev XDir (R : Type*) := Matrix L.Lens L.V R
abbrev YDir (R : Type*) := Matrix L.V L.Col R
abbrev ZDir (R : Type*) := Matrix L.Lens L.Col R
abbrev Shear (R : Type*) := Matrix L.Row L.V R

abbrev XY := L.XDir L.Zn × L.YDir L.Zn

abbrev book : Book := { σ := L.Axis, τ := L.Cell, d := L.d, m := L.m }

abbrev Leaf := L.book.Leaf
abbrev PadAll := L.Cell → L.Pad
abbrev Reg := L.Leaf × L.PadAll
abbrev Shell (H : Type) := L.XY × H
abbrev State (H : Type) := L.Reg × L.Shell H

abbrev PadRule (R : Type*) := (L.T → L.Zn) → Matrix L.Pad L.Pad R

variable {H : Type} {R S : Type*}

def cell (z : L.ZDir R) (c : L.Cell) : L.T → R :=
  fun i => z (c.2, i) c.1

def padAll [CommMonoid R] (p : L.PadRule R) (z : L.ZDir L.Zn) :
    Matrix L.PadAll L.PadAll R :=
  piKronecker fun c => p (L.cell z c)

structure PadRep [Semiring R] (p : L.PadRule R) : Prop where
  zero : p 0 = 1
  add (x y) : p (x + y) = p x * p y

section Blocks
variable [CommSemiring R] [CommSemiring S]

def hBlock (a : Matrix L.V L.V R) : Matrix L.Reg L.Reg R :=
  L.book.H (1 ⊗ₖ a) ⊗ₖ 1

def xBlock (p : L.PadRule R) (z : L.ZDir L.Zn) (r : L.Shear R) :
    Matrix L.Reg L.Reg R :=
  L.book.X (1 ⊗ₖ r) ⊗ₖ L.padAll p z

def yBlock (v : L.YDir R) : Matrix L.Reg L.Reg R :=
  L.book.Y v.vec ⊗ₖ 1

def zBlock (p : L.PadRule R) (z : L.ZDir L.Zn) (w : Matrix L.Row L.Col R) :
    Matrix L.Reg L.Reg R :=
  L.book.Z w.vec ⊗ₖ L.padAll p z

lemma padAll_zero {p : L.PadRule R} (hp : L.PadRep p) :
    L.padAll p 0 = 1 := by
  change piKronecker (fun _ : L.Cell => p 0) = _
  rw [hp.zero, piKronecker_one]

lemma padAll_add {p : L.PadRule R} (hp : L.PadRep p) (z z' : L.ZDir L.Zn) :
    L.padAll p (z + z') = L.padAll p z * L.padAll p z' := by
  change piKronecker (fun i => p (L.cell z i + L.cell z' i)) = _
  simp_rw [hp.add]
  rw [piKronecker_mul]
  rfl

lemma map_padAll (p : L.PadRule R) (z) (φ : R →+* S) :
    (L.padAll p z).map φ = L.padAll (fun a => (p a).map φ) z :=
  (piKronecker_map _ φ).symm

variable (a a' : Matrix L.V L.V R) (v v' : L.YDir R)
variable (p : L.PadRule R) (z z' : L.ZDir L.Zn)
variable (r r' : L.Shear R) (w w' : Matrix L.Row L.Col R)

lemma map_hBlock (φ : R →+* S) :
    (L.hBlock a).map φ = L.hBlock (a.map φ) := by
  simp [hBlock, map_kronecker, Book.map_H]

lemma map_xBlock (φ : R →+* S) :
    (L.xBlock p z r).map φ = L.xBlock (fun a => (p a).map φ) z (r.map φ) := by
  simp [xBlock, map_kronecker, Book.map_X, map_padAll]

lemma map_yBlock (φ : R →+* S) :
    (L.yBlock v).map φ = L.yBlock (v.map φ) := by
  simp [yBlock, map_kronecker, Book.map_Y, vec_map]

@[simp] lemma hBlock_one :
    L.hBlock (1 : Matrix _ _ R) = 1 := by simp [hBlock]

lemma hBlock_mul :
    L.hBlock a * L.hBlock a' = L.hBlock (a * a') := by
  simp [hBlock, ← mul_kronecker_mul, Book.H_mul]

@[simp] lemma yBlock_zero :
    L.yBlock (0 : L.YDir R) = 1 := by simp [yBlock]

lemma yBlock_mul :
    L.yBlock v * L.yBlock v' = L.yBlock (v + v') := by
  simp [yBlock, ← mul_kronecker_mul, Book.Y_mul]

lemma xBlock_hBlock :
    L.xBlock p z r * L.hBlock a = L.hBlock a * L.xBlock p z (r * a) := by
  simp [xBlock, hBlock, ← mul_kronecker_mul, Book.X_H]

lemma hBlock_yBlock :
    L.hBlock a * L.yBlock v = L.yBlock (a * v) * L.hBlock a := by
  simp [hBlock, yBlock, ← mul_kronecker_mul, Book.H_Y, ← vec_mul_eq_mulVec]

variable {p} (hp : L.PadRep p)
include hp

lemma xBlock_zero : L.xBlock p 0 0 = 1 := by
  simp [xBlock, L.padAll_zero hp]

lemma zBlock_zero : L.zBlock p 0 0 = 1 := by
  simp [zBlock, L.padAll_zero hp]

lemma xBlock_mul :
    L.xBlock p z r * L.xBlock p z' r' = L.xBlock p (z + z') (r + r') := by
  simp [xBlock, ← mul_kronecker_mul, Book.X_mul, L.padAll_add hp, kronecker_add]

lemma zBlock_mul :
    L.zBlock p z w * L.zBlock p z' w' = L.zBlock p (z + z') (w + w') := by
  simp [zBlock, ← mul_kronecker_mul, Book.Z_mul, L.padAll_add hp]

lemma xBlock_yBlock :
    L.xBlock p (z + z') r * L.yBlock v =
      L.yBlock v * L.xBlock p z r * L.zBlock p z' (r * v) := by
  simp [xBlock, yBlock, zBlock, ← mul_kronecker_mul, Book.X_Y, L.padAll_add hp,
    ← vec_mul_eq_mulVec]

lemma zBlock_xBlock :
    L.zBlock p z w * L.xBlock p z' r = L.xBlock p z' r * L.zBlock p z w := by
  simp [zBlock, xBlock, ← mul_kronecker_mul, Book.Z_X, ← L.padAll_add hp, add_comm]

end Blocks

/-! ## Instructions

Raw X and Y have a finite increment depending on the spine,
and a polynomial shear or translation. X also acts on pads via
the product of its finite increment with current finite Y-state.
-/

def advX (dx : H → L.XDir L.Zn) : Equiv.Perm (L.Shell H) where
  toFun s := ((s.1.1 + dx s.2, s.1.2), s.2)
  invFun s := ((s.1.1 - dx s.2, s.1.2), s.2)
  left_inv s := by simp
  right_inv s := by simp

def advY (dy : H → L.YDir L.Zn) : Equiv.Perm (L.Shell H) where
  toFun s := ((s.1.1, s.1.2 + dy s.2), s.2)
  invFun s := ((s.1.1, s.1.2 - dy s.2), s.2)
  left_inv s := by simp
  right_inv s := by simp

def advH (σ : Equiv.Perm H) : Equiv.Perm (L.Shell H) :=
  Equiv.prodCongr (.refl L.XY) σ

@[simp] lemma advX_apply (dx : H → L.XDir L.Zn) (s) :
    L.advX dx s = ((s.1.1 + dx s.2, s.1.2), s.2) := rfl

@[simp] lemma advY_apply (dy : H → L.YDir L.Zn) (s) :
    L.advY dy s = ((s.1.1, s.1.2 + dy s.2), s.2) := rfl

@[simp] lemma advH_apply (σ : Equiv.Perm H) (s) :
    L.advH σ s = (s.1, σ s.2) := rfl

section
variable [DecidableEq H] [CommSemiring R] [CommSemiring S]
variable (p : L.PadRule R) (dx : H → L.XDir L.Zn) (dy : H → L.YDir L.Zn)
  (r : L.Shear R) (v : L.YDir R)

/-- X instruction (including pad action). -/
def rawX : Matrix (L.State H) (L.State H) R :=
  route (L.advX dx) fun s => L.xBlock p (dx s.2 * s.1.2) r

/-- Y instruction. -/
def rawY : Matrix (L.State H) (L.State H) R :=
  route (L.advY dy) fun _ => L.yBlock v

lemma map_rawX (φ : R →+* S) :
    (L.rawX p dx r).map φ = L.rawX (fun a => (p a).map φ) dx (r.map φ) := by
  simp [rawX, map_route, map_xBlock]

lemma map_rawY (φ : R →+* S) :
    (L.rawY dy v).map φ = L.rawY dy (v.map φ) := by
  simp [rawY, map_route, map_yBlock]

end

section Inflate

def inflateEquiv (H : Type) : ((H × L.Leaf) × (L.XY × L.PadAll)) ≃ L.State H where
  toFun := fun ((h, k), (xy, j)) => ((k, j), (xy, h))
  invFun := fun ((k, j), (xy, h)) => ((h, k), (xy, j))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Lift a drive command to the layout register by replication. -/
def inflate [Semiring R] (a : Matrix (H × L.Leaf) (H × L.Leaf) R) :
    Matrix (L.State H) (L.State H) R :=
  reindex (L.inflateEquiv H) (L.inflateEquiv H) (a ⊗ₖ 1)

variable [Semiring R] (a : Matrix (H × L.Leaf) (H × L.Leaf) R)

lemma inflate_apply (t s : L.State H) :
    L.inflate a t s =
      if t.2.1 = s.2.1 ∧ t.1.2 = s.1.2 then
        a (t.2.2, t.1.1) (s.2.2, s.1.1) else 0 := by
  change a (t.2.2,t.1.1) (s.2.2,s.1.1) * (1 : Matrix _ _ R) (t.2.1, t.1.2) (s.2.1, s.1.2) = _
  simp [one_apply]

lemma map_inflate [Semiring S] (φ : R →+* S) :
    (L.inflate a).map φ = L.inflate (a.map φ) := by
  rw [inflate, map_reindex, map_kronecker]
  simp [inflate]

end Inflate

open Fintype in
lemma near_inflate [NormedField R] [Fintype H]
    {a b : Matrix (H × L.Leaf) (H × L.Leaf) R} {r e : ℝ}
    (h : Near (r * card (H × L.Leaf)) e a b) :
    Near (r * card (L.State H)) e (L.inflate a) (L.inflate b) := by
  rw [inflate, inflate, ← card_congr (L.inflateEquiv H), card_prod, Nat.cast_mul, ← mul_assoc]
  rw [← add_zero e]
  exact (h.kronecker_right MatSmall.one).reindex _ _

lemma small_inflate [NormedField R]
    {a : Matrix (H × L.Leaf) (H × L.Leaf) R} {u : ℝ}
    (h : MatSmall u a) :
    MatSmall u (L.inflate a) := by
  rw [inflate, ← add_zero u]
  exact (h.kronecker MatSmall.one).reindex _ _

/-! ## The exact system

At a reference or saving place we arrange for the finite and
polynomial actions to have the required interaction. Finite
increments are expressed using a moving frame; we can twist to
keep the raw finite formulas the same even across two frame systems.
At a place of interest, use current Betti coordinates unless specified.
-/

section Sense
variable {α : Type}

def sense [Zero R] (ℓ : L.T → R) : Matrix L.Row L.Lens R :=
  .of fun i j => if i = j.1 then ℓ j.2 else 0

lemma sense_mul [Semiring R] (ℓ : L.T → R) (a : Matrix L.Lens α R) (i j) :
    (L.sense ℓ * a) i j = ℓ ⬝ᵥ fun t => a (i,t) j := by
  rw [mul_apply, Fintype.sum_prod_type]
  simp [sense, dotProduct]

def repeatRows [CommSemiring R] (r : GL L.T R) : GL L.Lens R where
  val := 1 ⊗ₖ r.val
  inv := 1 ⊗ₖ r⁻¹.val
  val_inv := by simp [← mul_kronecker_mul]
  inv_val := by simp [← mul_kronecker_mul]

lemma cell_repeatRows [CommSemiring R] (r : GL L.T R) (z : L.ZDir R) (c : L.Cell) :
    L.cell ((L.repeatRows r).val * z) c = r.val *ᵥ L.cell z c := by
  ext i
  change ((((1 : Matrix L.Row L.Row R) ⊗ₖ r.val) * z) (c.2,i) c.1) = _
  simp [mul_apply, Fintype.sum_prod_type, one_apply, mulVec, dotProduct, cell]

end Sense

/-- The comparison and pad of a complex realization, independent of spine. -/
structure System where
  C : GL L.V ℂ
  ℓ : L.T → ℂ
  /-- Sends current central coordinates to pad's coordinates. -/
  twist : GL L.T L.Zn
  p : L.PadRule ℂ
  padRep : L.PadRep p

scoped notation:max "castZ[" R "] " x:max => Matrix.map x (Int.castRingHom R)

namespace System
variable {L} (S : System L)

/-- Sends current X (or Z) coordinates to raw. -/
def turn := L.repeatRows S.twist

variable (a b : GL L.V ℤ)
variable (x x' : L.XDir ℤ) (y y' : L.YDir ℤ) (z z' : L.ZDir ℤ)

/-- dR action on V of a current Betti transformation. -/
def lin : Matrix L.V L.V ℂ := S.C.val * castZ[ℂ] a.val * S.C⁻¹.val

def shear : L.Shear ℂ := L.sense S.ℓ * castZ[ℂ] x * S.C⁻¹.val

def liftY := S.C.val * castZ[ℂ] y

def liftZ := L.sense S.ℓ * castZ[ℂ] z

def dx (x : L.XDir ℤ) (f : GL L.V L.Zn) : L.XDir L.Zn :=
  S.turn.val * castZ[L.Zn] x * f.val

def HB := L.hBlock (S.lin a)

def XB (u : L.YDir L.Zn) :=
  L.xBlock S.p (S.turn.val * castZ[L.Zn] x * u) (S.shear x)

def YB := L.yBlock (S.liftY y)

def ZB := L.zBlock S.p (S.turn.val * castZ[L.Zn] z) (S.liftZ z)

lemma lin_one : S.lin 1 = 1 := by simp [lin]

lemma lin_mul : S.lin (a * b) = S.lin a * S.lin b := by
  simp [lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

lemma shear_mul : S.shear (x * a.val) = S.shear x * S.lin a := by
  simp [shear, lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

lemma liftY_mul : S.liftY (a.val * y) = S.lin a * S.liftY y := by
  simp [liftY, lin, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

lemma liftZ_mul : S.liftZ (x * y) = S.shear x * S.liftY y := by
  simp [liftZ, shear, liftY, Matrix.map_mul, Matrix.mul_assoc, -Int.coe_castRingHom]

@[simp] lemma HB_one : S.HB 1 = 1 := by simp [HB, lin_one]

lemma HB_mul : S.HB a * S.HB b = S.HB (a * b) := by
  rw [HB, HB, HB, hBlock_mul, lin_mul]

@[simp] lemma YB_zero : S.YB 0 = 1 := by simp [YB, liftY]

lemma YB_mul : S.YB y * S.YB y' = S.YB (y + y') := by
  simp [YB, liftY, yBlock_mul, Matrix.map_add, Matrix.mul_add]

@[simp] lemma ZB_zero : S.ZB 0 = 1 := by simp [ZB, liftZ, L.zBlock_zero S.padRep]

lemma ZB_mul : S.ZB z * S.ZB z' = S.ZB (z + z') := by
  simp [ZB, liftZ, zBlock_mul, Matrix.map_add, Matrix.mul_add, S.padRep]

variable (u : L.YDir L.Zn)

@[simp] lemma XB_zero : S.XB 0 u = 1 := by simp [XB, shear, L.xBlock_zero S.padRep]

lemma XB_mul : S.XB x u * S.XB x' u = S.XB (x + x') u := by
  simp [XB, shear, Matrix.map_add, Matrix.mul_add, Matrix.add_mul, xBlock_mul, S.padRep]

lemma XB_YB :
    S.XB x (u + castZ[L.Zn] y) * S.YB y =
      S.YB y * S.XB x u * S.ZB (x * y) := by
  unfold XB YB ZB
  rw [Matrix.mul_add, Matrix.map_mul, liftZ_mul]
  rw [← Matrix.mul_assoc S.turn.val _ (castZ[L.Zn] y)]
  apply xBlock_yBlock
  exact S.padRep

lemma ZB_XB : S.ZB z * S.XB x u = S.XB x u * S.ZB z := by
  apply zBlock_xBlock
  exact S.padRep

lemma XB_HB :
    S.XB x (castZ[L.Zn] a.val * u) * S.HB a = S.HB a * S.XB (x * a.val) u := by
  unfold XB HB
  rw [xBlock_hBlock, Matrix.map_mul, shear_mul]
  simp only [Matrix.mul_assoc]

lemma HB_YB :
    S.HB a * S.YB y = S.YB (a.val * y) * S.HB a := by
  unfold HB YB
  rw [hBlock_yBlock, liftY_mul]

end System

def dy (f : GL L.V L.Zn) (y : L.YDir ℤ) :=
  f⁻¹.val * castZ[L.Zn] y

def permY (F : H → GL L.V L.Zn) (y : L.YDir ℤ) :=
  L.advY fun h => L.dy (F h) y

namespace System
variable {L} (S : System L) (F : H → GL L.V L.Zn)
variable (a b : GL L.V ℤ)
variable (x x' : L.XDir ℤ) (y y' : L.YDir ℤ) (z z' : L.ZDir ℤ)

def permX :=
  L.advX fun h => S.dx x (F h)

variable [DecidableEq H]

/-- Exact shear command. -/
def X : Matrix (L.State H) (L.State H) ℂ :=
  L.rawX S.p (fun h => S.dx x (F h)) (S.shear x)

/-- Exact translation command. -/
def Y : Matrix (L.State H) (L.State H) ℂ :=
  L.rawY (fun h => L.dy (F h) y) (S.liftY y)

/-- Exact central command. -/
def Z (H : Type) [DecidableEq H] (z : L.ZDir ℤ) : Matrix (L.State H) (L.State H) ℂ :=
  blockDiagonal fun _ => S.ZB z

/-- Reference ideal motion. -/
def refH (g : Equiv.Perm H) : Matrix (L.State H) (L.State H) ℂ :=
  route (L.advH g) fun _ => S.HB a

lemma X_eq :
    S.X F x = route (S.permX F x) fun s =>
      S.XB x ((F s.2).val * s.1.2) := by
  simp only [X, rawX, permX, XB, dx, Matrix.mul_assoc]

lemma Y_eq :
    S.Y F y = route (L.permY F y) fun _ => S.YB y := rfl

@[simp] lemma X_zero : S.X F 0 = 1 := by
  have h : (S.permX F 0 : L.Shell H → _) = id := funext fun s => by simp [permX, dx]
  simp only [X_eq, h, XB_zero, route_one]

@[simp] lemma Y_zero : S.Y F 0 = 1 := by
  have h : (L.permY F 0 : L.Shell H → _) = id := funext fun s => by simp [permY, dy]
  simp only [Y_eq, h, YB_zero, route_one]

@[simp] lemma Z_zero : S.Z H 0 = 1 := by
  unfold Z; simp only [ZB_zero]
  exact blockDiagonal_one

@[simp] lemma refH_one : S.refH 1 (1 : Equiv.Perm H) = 1 := by
  unfold refH
  simp only [HB_one]
  exact route_one

variable [Fintype H]

lemma Z_mul : S.Z H z * S.Z H z' = S.Z H (z + z') := by
  rw [Z, Z, ← blockDiagonal_mul, Z]
  exact congrArg blockDiagonal (funext fun _ => S.ZB_mul z z')

lemma refH_mul (g g' : Equiv.Perm H) :
    S.refH a g * S.refH b g' = S.refH (a * b) (g * g') := by
  simp only [refH, route_mul, HB_mul]
  rfl

lemma X_mul : S.X F x * S.X F x' = S.X F (x + x') := by
  rw [X_eq, X_eq, route_mul, X_eq]
  have e : S.permX F x ∘ S.permX F x' = S.permX F (x + x') := by
    funext s
    simp [permX, dx, Matrix.map_add, Matrix.add_mul, Matrix.mul_add]
    rw [add_assoc, add_comm (_ * _) (_ * _)]
  rw [e]
  exact congrArg _ (funext fun _ => S.XB_mul ..)

lemma Y_mul : S.Y F y * S.Y F y' = S.Y F (y + y') := by
  rw [Y_eq, Y_eq, route_mul, Y_eq, YB_mul]
  have e : L.permY F y ∘ L.permY F y' = L.permY F (y + y') := by
    funext s
    simp [permY, dy, Matrix.map_add, Matrix.mul_add]
    rw [add_assoc, add_comm (_ * _) (_ * _)]
  rw [e]

lemma X_Y :
    S.X F x * S.Y F y = S.Y F y * S.X F x * S.Z H (x * y) := by
  rw [X_eq, Y_eq, route_mul, route_mul, Z, route_mul_blockDiagonal,
    show S.permX F x ∘ L.permY F y = L.permY F y ∘ S.permX F x from rfl]
  refine congrArg _ (funext fun s => ?_)
  change S.XB x ((F s.2).val * (s.1.2 + ((F s.2)⁻¹.val * castZ[L.Zn] y))) * _ = _
  rw [Matrix.mul_add, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, XB_YB]

lemma commutator :
    S.X F (-x) * S.Y F (-y) * (S.X F x * S.Y F y) = S.Z H (x * y) := by
  rw [S.X_Y F x y, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (S.Y F (-y)), Y_mul, neg_add_cancel, Y_zero, Matrix.mul_one,
    X_mul, neg_add_cancel, X_zero, Matrix.one_mul]

lemma refH_Y (g : Equiv.Perm H)
    (h : ∀ i, (F (g i)).val = castZ[L.Zn] a.val * (F i).val) :
    S.refH a g * S.Y F y = S.Y F (a.val * y) * S.refH a g := by
  rw [Y_eq, Y_eq, refH, route_mul, route_mul, HB_YB]
  suffices L.advH g ∘ L.permY F y = L.permY F (a.val * y) ∘ L.advH g by rw [this]
  funext s
  suffices L.dy (F s.2) y = L.dy (F (g s.2)) (a.val * y) by
    simp only [Function.comp_apply, permY, advY_apply, advH_apply, this]
  rw [dy, dy, Matrix.map_mul]
  have e : castZ[L.Zn] a.val = (F (g s.2)).val * (F s.2)⁻¹.val := by
    rw [h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (F (g s.2))⁻¹.val, Units.inv_mul, Matrix.one_mul]

lemma refH_Y_inv (g : Equiv.Perm H)
    (h : ∀ i, (F (g i)).val = castZ[L.Zn] a.val * (F i).val) :
    S.refH a g * S.Y F y * S.refH a⁻¹ g⁻¹ = S.Y F (a.val * y) := by
  rw [S.refH_Y F a y g h, Matrix.mul_assoc, refH_mul,
    mul_inv_cancel, mul_inv_cancel, refH_one, Matrix.mul_one]

end System

/-! A general motion used for tiled gates: the scalar wire on H,
with a linear action attached to each edge. -/

namespace System
variable {L} (S : System L)
variable (c : Matrix H H ℂ) (a : H → H → GL L.V ℤ)

def bare : Matrix (H × L.Leaf) (H × L.Leaf) ℂ :=
  .of fun j i => c j.1 i.1 * L.book.H (1 ⊗ₖ S.lin (a j.1 i.1)) j.2 i.2

def wire := L.inflate (S.bare c a)

lemma blockAt_wire (t s : L.Shell H) :
    blockAt (S.wire c a) t s =
      if t.1 = s.1 then c t.2 s.2 • S.HB (a t.2 s.2) else 0 := by
  ext ⟨j,u⟩ ⟨i,v⟩
  rw [blockAt_apply, wire, inflate_apply]
  by_cases he : t.1 = s.1
  · rw [ite_eq_left he]
    simp [bare, HB, hBlock, he, one_apply]
  · rw [ite_eq_right he]
    simp [he]

lemma refH_wire [DecidableEq H] (g : Equiv.Perm H) (a : GL L.V ℤ) :
    S.refH a g = S.wire (basisMap ℂ g) (fun _ _ => a) := by
  refine block_ext ?_
  rintro ⟨xy',h'⟩ ⟨xy,h⟩
  rw [refH, blockAt_route, blockAt_wire]
  simp [basisMap_apply, ite_smul, ite_and]

end System
end Layout
end OAI.NumberTheory.Transcendence.Exponential.Lift
