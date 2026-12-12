module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.Setup
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Coordinates with two tested rows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix

/-- Two distinguished rows alongside free coordinates. We order according
to interpolation depth: disagreement, reference, free. -/
abbrev Axes (U : Type) := Unit ⊕ Unit ⊕ U

abbrev disRow {U : Type} : Axes U := .inl ()
abbrev refRow {U : Type} : Axes U := .inr (.inl ())
abbrev freeRow {U : Type} (i : U) : Axes U := .inr (.inr i)

/-- Split off two row readings from the top de Rham coordinates. -/
structure Screen (T U : Type) [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U] where
  q : Matrix (Axes U) T ℚ
  e : Matrix T (Axes U) ℚ
  qe : q * e = 1
  eq_ : e * q = 1
  integral (i j) : ∃ z : ℤ, e i j = z

variable {T U : Type} [Fintype T] [DecidableEq T] [Fintype U] [DecidableEq U]

namespace Screen

variable (S : Screen T U)

def warp (r : ℕ) : Warp T U where
  r := r
  slopes := S.e.submatrix id freeRow

/-- Deformation offset, negative to cancel the arithmetic reading. -/
def bias (u v : ℚ) : T → ℚ :=
  fun i => -(S.e i refRow * u + S.e i disRow * v)

variable (R : Type) [CommRing R] [Algebra ℚ R]

def Q : Matrix (Axes U) T R := S.q.map (algebraMap ℚ R)
def E : Matrix T (Axes U) R := S.e.map (algebraMap ℚ R)

lemma QE : S.Q R * S.E R = 1 := by
  simp [Q, E, ← Matrix.map_mul, S.qe, Matrix.map_one]

lemma EQ : S.E R * S.Q R = 1 := by
  simp [Q, E, ← Matrix.map_mul, S.eq_, Matrix.map_one]

variable {R}

lemma warp_read (r : ℕ) (u v : ℚ) (w : U → R) (ε : R) :
    S.Q R *ᵥ (S.warp r).z (S.bias u v) (algebraMap ℚ R) w ε =
      Sum.elim (fun _ => -(ε^r * algebraMap ℚ R v))
        (Sum.elim (fun _ => -(ε^r * algebraMap ℚ R u)) w) := by
  refine Eq.trans ?_ (one_mulVec _)
  rw [← S.QE R, ← mulVec_mulVec]
  congr 1
  ext i
  simp [warp, Warp.z, bias, E, mulVec, dotProduct, Axes, Fintype.sum_sum_type, refRow,
    disRow, freeRow]
  ring

include S

lemma axes_card : Fintype.card (Axes U) = Fintype.card T := by
  have h := trace_mul_comm S.q S.e
  rw [S.qe, S.eq_, trace_one, trace_one] at h
  exact_mod_cast h

lemma card : Fintype.card T = Fintype.card U + 2 := by
  rw [← S.axes_card]
  simp [Axes]
  omega

end Screen
end OAI.NumberTheory.Transcendence.MumfordTate.B
