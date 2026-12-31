module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter

/-!
# Matrices for paired badges

A badge at an anchor has 'active' vertices probing that anchor,
and a passive half that can be coupled to the passive half of another badge
after the fact. Entries use units giving unshifted diagonals 4 and 4/3,
respectively. A paired set is governed by the doubled wiring block

             4  1
             1  (1 − J/2)⁻¹

where J is the pairing matrix. Upon eliminating anchors and hidden
structure, this probes an inverse with denominator `3 − X + J/2`,
X the covariance on the chosen anchors. Each active and passive half is
repeated a times; here a is the *integer* mode weight.

An unpaired badge uses an extra diagonal increment on every passive vertex
recovering the width cost of omitted edges.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var


open scoped Ac

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}

namespace ModeAlg

variable (M : ModeAlg) {ι κ : Type}

/-- Integer mode weight, used when a has been shown integral. -/
abbrev mass : ℕ := ⌊M.a⌋₊

abbrev Layers (ι : Type) := (ι ⊕ ι) × Fin M.mass

open Classical in
def coupling (σ : Equiv.Perm ι) : M.Sq ι :=
  Matrix.of fun i j => if σ i = j ∧ i ≠ j then 1 else 0

open Classical in
def wire (σ : Equiv.Perm ι) : M.Sq (ι ⊕ ι) :=
  Matrix.fromBlocks ((4 : ℝ) • 1) 1 1
    ((4/3 : ℝ) • 1 + (2/3 : ℝ) • M.coupling σ)

open Classical in
def halfPass (σ : Equiv.Perm ι) : M.Sq (M.Layers ι) :=
  Matrix.diagonal fun i =>
    Sum.elim (fun _ => 0) (fun j => if σ j = j then 1 else 0) i.1


open Classical in
/-- Matrix in shifted units; see `MatrixVolume.actual`. -/
def wired (σ : Equiv.Perm ι) (u : ℝ) : M.Sq (M.Layers ι) :=
  (M.wire σ).submatrix Prod.fst Prod.fst +
    (1 - M.a⁻¹) • 1 + u • M.halfPass σ

def active (f : ι ↪ κ) : M.Rect κ (M.Layers ι) :=
  (Matrix.fromCols (M.entry f) 0).submatrix id Prod.fst

end ModeAlg

namespace Meter

variable (L : Meter M P) (m : Machine P) {ι : Type}

def badgeSheet (f : ι ↪ m.A.pos) (σ : Equiv.Perm ι) (u : ℝ) :
    M.Sq (m.rows ⊕ M.Layers ι) :=
  M.attach (L.sheet m) (Matrix.fromRows (M.active f) 0) (M.wired σ u)

end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

