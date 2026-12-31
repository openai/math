module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Clash
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.ArithmeticGeometry.Langlands.Word.Defs
public import OAI.Combinatorics.Langlands.LogSize

/-!
# Stage skins

Data for encoding the archive flags. Low column families use `α` for a
fixed basis (full sublattice); helper high rows have prescribed residue
modulo p. Against lows the row × column matrix is a prompt for a carry
estimate of chosen sections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open ArithmeticGeometry.Langlands

open Matrix

variable {p : ℕ} [Fact p.Prime]

/-- Word alphabet in a single unit, at prefix precision k. -/
abbrev ReelDigit (p : ℕ) [Fact p.Prime] (k : ℕ) := Word ℚ_[p] k

/-- Residue of a coefficient. -/
def spool (k : ℕ) : ℤ_[p] →+* ReelDigit p k :=
  Word.mk k

/-- Use prefix coordinatewise. -/
def trim {I : Type} {k b : ℕ} (h : k ≤ b) :
    (I → ReelDigit p b) →+ (I → ReelDigit p k) where
  toFun x i := Word.reduce h (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

/-- Variance per nat (one unit = b-digit word). -/
def Stage.rate (s : Stage) (p : ℕ) : ℝ := (s.b * Real.log p)⁻¹

theorem Stage.rate_pos (s : Stage) (p : ℕ) [Fact p.Prime] : 0 < s.rate p :=
  inv_pos.mpr (mul_pos (Nat.cast_pos.mpr s.b_pos) <|
    Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt))

namespace Blocks

open Combinatorics.Langlands

variable (B : Blocks p)

abbrev Letter (k : ℕ) := B.Y → ReelDigit p k

abbrev Tape (s : Stage) (J : ℕ) := B.Ax J → ReelDigit p s.b

/-- Section for the suffix reading. -/
structure Fill (s : Stage) (k : ℕ) where
  le : k ≤ s.b
  put : B.Letter k → B.Letter s.b
  trim_put (u) : trim le (put u) = u
  put_zero : put 0 = 0

attribute [simp] Fill.trim_put Fill.put_zero

/-- Possible residual discrepancies at a prompt. -/
def Fill.carries {B : Blocks p} {s : Stage} {k k' : ℕ} (x : B.Fill s k)
    (y : B.Fill s k') (M : Matrix B.Y B.Y ℤ_[p]) : Set (B.Letter s.b) :=
  {z | trim y.le z = 0 ∧ ∃ u u' v v', z =
    (M.map (spool s.b)) *ᵥ (x.put u - x.put u') - (y.put v - y.put v')}

/-- Data common to all layouts. -/
structure Skins (s : Stage) (ε : ℝ) where
  α : Matrix B.X B.X ℤ_[p]
  β : Matrix B.X B.X ℤ_[p]
  d : ℕ
  low : s.kx + d ≤ s.b
  coeff : β * α = (p : Matrix B.X B.X ℤ_[p]) ^ d
  x : B.Fill s s.kx
  y : B.Fill s s.ky
  x_small : logSize (x.carries x 1) ≤ ε * s.b
  y_small : logSize (y.carries y 1) ≤ ε * s.b

/-- Low label data in block i: a perturbation of the standard column block
in the α-coordinates. -/
structure Low (i : Fin B.r) where
  c : Matrix B.X B.Y ℤ_[p]
  close (u v) : (p : ℤ_[p]) ∣ c u v - (1 : Matrix B.X B.X _) u (i,v)

/-- Helper label data in block i: like low labels, a perturbation, now
of the standard row block (no change of coordinates). -/
structure Helper (i : Fin B.r) where
  a : Matrix B.Y B.X ℤ_[p]
  close (u v) : (p : ℤ_[p]) ∣ a u v - (1 : Matrix B.X B.X _) (i,u) v

variable {B} {s : Stage} {ε : ℝ} {j j' : Fin B.r}

/-- Edge budget on a helper high layout. -/
def Skins.fitsHelper (t : B.Skins s ε)
    (l : B.Low j) (h : B.Helper j') : Prop :=
  logSize (t.x.carries t.x (h.a * t.α * l.c)) ≤ ε * s.b

/-- Edge budget on a main high layout labeled by row a. -/
def Skins.fitsMain (t : B.Skins s ε)
    (l : B.Low j) (a : Matrix B.Y B.X ℤ_[p]) : Prop :=
  logSize (t.x.carries t.y (a * t.α * l.c)) ≤ ε * s.b

end Blocks
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
