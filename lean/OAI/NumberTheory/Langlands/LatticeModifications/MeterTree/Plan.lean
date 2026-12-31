module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.CircuitIndex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Module.Prod

/-!
# Temperature, shear and fee of a meter tree

Heat each pool uniformly *before* normal and insertion moves, so that the
fresh helper and carry will have the same temperature at their move.
Fees are relative to charging all terminal temperatures at the original
indices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

/-- Shearing coefficients at normal and insertion moves. -/
structure Coil (T : MeterTree) where
  ins : T.Edge → ℚ
  normal : T.Pool → ℚ

/-- Temperature increments at insertion moves, then (second field)
those at normal moves (use zero if absent). -/
abbrev Dial (T : MeterTree) := (T.Edge → ℝ) × (T.Pool → ℝ)

variable {T : MeterTree}

variable (D : T.Dial)

/-- Increment from normal move. -/
def spark (r : T.Row) := if r.2.val then D.2 r.1 else 0

def atCarry (l : T.Lane) : T.Path → ℝ
  | [] => spark D (none, l)
  | none :: w => atCarry l w
  | some j :: w => atCarry l w + if h : w.length < T.N then D.1 ⟨l, w, h, j⟩ else 0

def preheat : T.Pool → ℝ
  | none => 0
  | some e => atCarry D e.lane e.path - spark D e.dst

def startTemp (r : T.Row) := preheat D r.1 + spark D r

/-- Final temperature slate. -/
def temp (r : T.Row) : ℝ :=
  startTemp D r + match feed r with
  | none => 0
  | some e => D.1 e

/-- caps and defect bounds by node depth. -/
structure Reserve where
  cap : ℕ → ℝ
  defect : ℕ → ℝ

def need (R : Reserve) : T.Pool → ℝ
  | none => R.cap 0
  | some e => R.cap e.path.length

structure Fits (R : Reserve) (L : ℕ) : Prop where
  le : L ≤ T.N
  pos (n : ℕ) (hn : n ≤ L) : 0 < R.cap n
  nonneg (n : ℕ) (hn : n < L) : 0 ≤ R.defect n
  low (e : T.Edge) (he : e.path.length < L) :
    R.defect e.path.length + R.cap (e.path.length + 1) ≤ D.1 e
  spread (e : T.Edge) (he : e.path.length < L) (j : Fin T.B) (hj : e.slot < j) :
    R.defect e.path.length + R.cap (e.path.length + 1)
      + D.1 {e with slot := j} ≤ D.1 e
  high (e : T.Edge) (he : e.path.length < L) :
    D.1 e + R.cap (e.path.length + 1) ≤ R.cap e.path.length
  normal (q : T.Pool) : 0 ≤ D.2 q ∧ D.2 q ≤ D.2 none

/-! Shear matrix directly as parent-adding recursion. -/

variable (C : T.Coil)

def Coat (i j : T.Row) : ℚ :=
  (if i = j then 1 else 0) +
    if i.2.val ∧ j = (i.1, T.left) then C.normal i.1 else 0

/-- Matrix truncated at ancestor distance n. -/
def Coil.approx : ℕ → T.Row → T.Row → ℚ
  | 0, i, j => Coat C i j
  | n+1, i, j => Coat C i j + match feed i with
    | none => 0
    | some e => C.ins e * Coil.approx n e.src j

def Coil.mat : Matrix T.Row T.Row ℚ := Matrix.of (C.approx T.N)

def Coil.top (L : ℕ) : T.Coil where
  ins e := if e.path.length < L then C.ins e else 0
  normal q := if T.level q ≤ L then C.normal q else 0

def mask (L : ℕ) (x : T.Row → ℝ) (i : T.Row) : ℝ :=
  if T.level i.1 ≤ L then x i else 0

/-- Fee increments: index changes relative to **initial** charged
row, losses in log units (multiply by sector scale s). Set absent normal
entries to zero. -/
structure Ticket (T : MeterTree) where
  delta : T.Edge → ℝ
  loss : T.Edge → ℝ
  normalDelta : T.Pool → ℝ
  normalLoss : T.Pool → ℝ

def bill (b : T.Ticket) (s : ℝ) (L : ℕ) : ℝ :=
  ∑ e : T.Edge with e.path.length < L, (D.1 e * b.delta e + s * b.loss e) +
  ∑ q : T.Pool with T.level q ≤ L, (D.2 q * b.normalDelta q + s * b.normalLoss q)

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
