module

public import OAI.NumberTheory.Transcendence.Compiler.Basic

/-!
# Fixed recipes

Commands for elementary stations and memory shifts/dilations.
Requirement for the fixed recipe implementing the good action at
any sector where read and write decoding succeed.

The commands are listed **in matrix execution order** (command zero
first, then command one multiplied on the left). Hence evaluation
runs backward: when using a polynomial substitution viewpoint, the
*last* command's action on points is applied *first*.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix

inductive Cmd (M R W : Type)
  | read (j : M) (r : R)
  | write (j : M) (w : W)
  | shift (j : M)
  | scale (j : M)

namespace Cmd

variable {M R W H : Type} {K : Type*}

/-- The two commands with an actual probe. -/
def Station : Cmd M R W → Prop
  | .read .. => True
  | .write .. => True
  | _ => False

open Classical in
/-- The action (in evaluation coordinates). -/
def act [Semiring K] (cmd : Cmd M R W)
    (r : R → (H → K) → K) (w : W → H → K) (a : K)
    (y : H → K) (m : M → K) : (H → K) × (M → K) :=
  match cmd with
  | .read j t =>
      (y, fun i => if i = j then m i + a * r t y else m i)
  | .write j t =>
      (fun h => y h + (a * m j) * w t h, m)
  | .shift j =>
      (y, fun i => if i = j then m i + a else m i)
  | .scale j =>
      (y, fun i => if i = j then a * m i else m i)

/-- Run the commands backward. -/
def exec [Semiring K] (c : ℕ → Cmd M R W)
    (r : R → (H → K) → K) (w : W → H → K) (a : ℕ → K) :
    ℕ → (H → K) → (M → K) → (H → K) × (M → K)
  | 0, y, m => (y, m)
  | n+1, y, m =>
      let z := (c n).act r w (a n) y m
      exec c r w a n z.1 z.2

end Cmd

section Decode

variable {B H R W : Type} [Fintype R] [Fintype W]

/-- Row `j` of the left multiplier and shift decode coordinate `j`. -/
def DecodesRead (L : Matrix (B ⊕ H) R ℂ) (d : B ⊕ H → ℂ)
    (r : R → (H → ℂ) → ℂ) (z : B → ℂ) : Prop :=
  ∀ y, L *ᵥ (fun i => r i y) + d = Sum.elim z y

open Classical in
/-- Write vectors linearly span the whole state-variable space. -/
def DecodesWrite (L : Matrix H W ℂ) (w : W → H → ℂ) : Prop :=
  ∀ j h, ∑ i, L j i * w i h = if h = j then 1 else 0

/--
A program works if its non-station parameters (for shift and scale)
can be chosen based on just the *decoders*, independently of the
sector's coordinates and probes. Station commands will be used with
scalar `1`. No constraint on probes in sectors that fail decoding.
-/
def Programmable (c : ℕ → Cmd (B ⊕ H) R W) (len : ℕ) : Prop :=
  ∀ (Lr : Matrix (B ⊕ H) R ℂ) (d : B ⊕ H → ℂ)
    (Lw : Matrix H W ℂ) (E : ℝ), 1 ≤ E →
    (∀ i j, ‖Lr i j‖ ≤ E) →
    (∀ i, ‖d i‖ ≤ E) →
    (∀ i j, ‖Lw i j‖ ≤ E) →
    ∃ a : ℕ → ℂ,
      (∀ n, ‖a n‖ ≤ 2 * E) ∧
      (∀ n, (c n).Station → a n = 1) ∧
      ∀ r w z, DecodesRead Lr d r z → DecodesWrite Lw w →
      ∀ y x t, Cmd.exec c r w a len y (Sum.elim x t) =
        (t, Sum.elim (x - z) y)

end Decode

/-- Short fixed program. -/
structure Recipe (B H R W : Type) [Fintype B] [Fintype H] [Fintype R] [Fintype W] where
  len : ℕ
  cmds : ℕ → Cmd (B ⊕ H) R W
  short : len ≤
    100 * (Fintype.card B + Fintype.card H) * (Fintype.card R + Fintype.card W + 1)
  works : Programmable cmds len

/-- Every nonempty-base shape admits a recipe. -/
class HasRecipes : Prop where
  make (B H R W : Type) [Fintype B] [Fintype H] [Fintype R] [Fintype W] :
    Nonempty B → Nonempty (Recipe B H R W)

end OAI.NumberTheory.Transcendence.Compiler
