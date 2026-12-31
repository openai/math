module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Length configurations

Common indices, colors, lifted chambers, shifts, speeds, reference volumes and
polarization map. See Paper 4 `tag:polar`, `tag:native`, Paper 5 `face:color`.
One panel per leg (rank-one modification here), plus the auxiliary projective panels.
Jumps are the changes used in the reading representation (omitting zero-class scalar
shutters). We also allow dummy jumps marking the endpoints of a leg interval, so
there is room to perturb the actual jumps inside. These coordinates are ignored in
the physics and have class zero in `tag:jump`. This implements the margin convention
of `face:color` (intervals as well as individual subclocks). `band` puts an upper
bound on log-time spread within a leg, to be chosen small depending on the modification
data.

A color's coordinates are *log* lengths. Except where noted, times are unfolded.
The auxiliary factors have two jumps each, unaffected by folds or shifts. A fold is
a turn number for each leg and a permutation specifying their folded order.

We impose strict inequalities; margins can be expressed by compact containment in
open sets. A lifted chamber requires common order and fold numbers, all jumps on a
leg folded together, their closed intervals disjoint in an open period. The period
cut itself can slide; if a fixed cut is needed across several colors one may impose
extra range conditions.

Shapes can use any finite indexing type of colors, e.g. a (nonempty) finite set, or
a list viewed as an array.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- Order and turns for a lifted chamber. -/
@[ext]
structure Fold (Leg : Type) where
  turn : Leg → ℤ
  order : List Leg
  nodup : order.Nodup
  mem : ∀ i, i ∈ order

/-- Static layout for clocks. -/
structure ClockData (Leg : Type) where
  auxN : ℕ
  /-- Panel dimensions. -/
  dim : Leg ⊕ Fin auxN → ℕ
  /-- Number of jumps on each leg. -/
  jumps : Leg → ℕ
  /-- Index of first actual jump (panel onset). -/
  onsetLeg : (i : Leg) → Fin (jumps i)
  /-- Strict upper bound on log length spread within each leg. -/
  band : ℝ
  jumps_pos : ∀ i, 0 < jumps i
  band_pos : 0 < band
  /-- Strict upper bound on log length spread within each auxiliary panel.
  Can be set to the log period at a fixed donor. -/
  auxCap : {x : ℝ // 1 ≤ x} := ⟨1, le_rfl⟩
  /-- A hardware dial for worker perturbations (on all panels). Bounds
  their amplitude on the log-time axis. -/
  knob : {x : ℝ // 0 < x} := ⟨1, zero_lt_one⟩

variable {Leg : Type}

namespace Fold

/-- Change order by moving the last leg at the cut to the front. -/
def Rotate (f g : Fold Leg) : Prop :=
  ∃ l i, f.order = l ++ [i] ∧ g.order = i :: l ∧
    g.turn i = f.turn i + 1 ∧ ∀ j, j ≠ i → g.turn j = f.turn j

/-- Adjacent swap wall (exchange with distinct turn numbers). -/
def Wall (f g : Fold Leg) : Prop :=
  f.turn = g.turn ∧
    ∃ l i j r, f.order = l ++ i :: j :: r ∧ g.order = l ++ j :: i :: r ∧
      f.turn i ≠ f.turn j

/-- Add turns, keeping order. -/
def addTurns (f : Fold Leg) (k : Leg → ℤ) : Fold Leg :=
  { f with turn := f.turn + k }

/-- The shifts to subtract. -/
def lag (f : Fold Leg) (p : ℕ) : Leg → ℝ :=
  fun i ↦ (f.turn i : ℝ) * Real.log p

end Fold

namespace ClockData

variable (c : ClockData Leg)

/-- The auxiliary factors. -/
abbrev Aux := Fin c.auxN

/-- Panels. -/
abbrev Panel := Leg ⊕ c.Aux

/-- Total dimension. -/
def totalDim [Fintype Leg] := ∑ i : c.Panel, c.dim i

/-- Number of jumps. -/
abbrev num : c.Panel → ℕ
  | .inl i => c.jumps i
  | .inr _ => 2

lemma num_pos (i : c.Panel) : 0 < c.num i := by
  cases i with
  | inl i => exact c.jumps_pos i
  | inr _ => exact Nat.zero_lt_succ _

/-- Jump indices. -/
abbrev Jump := Σ i : c.Panel, Fin (c.num i)

/-- First jump on a panel. -/
def first (i : c.Panel) : c.Jump :=
  ⟨i, ⟨0, c.num_pos i⟩⟩

/-- Index of first actual jump. -/
def onsetIdx : (i : c.Panel) → Fin (c.num i)
  | .inl i => c.onsetLeg i
  | .inr _ => (0 : Fin 2)

/-- First actual jump. -/
def onset (i : c.Panel) : c.Jump :=
  ⟨i, c.onsetIdx i⟩

/-- Color coordinates (log lengths). -/
abbrev Color := c.Jump → ℝ

/-- Time on one panel. -/
def time (t : c.Color) (i : c.Panel) (j : Fin (c.num i)) : ℝ :=
  t ⟨i, j⟩

/-- Extend by zero on auxiliaries. -/
def extend {G : Type*} [Zero G] (r : Leg → G) : c.Panel → G :=
  Sum.elim r 0

/-- Add an offset to each leg. -/
def shift (r : Leg → ℝ) (t : c.Color) : c.Color :=
  fun j ↦ t j + c.extend r j.1

/-- Clocks after folding. -/
def fold (p : ℕ) (f : Fold Leg) (t : c.Color) : c.Color :=
  c.shift (-f.lag p) t

/-- Order of two legs. -/
def Before (t : c.Color) (i i' : Leg) : Prop :=
  ∀ j j', c.time t (.inl i) j < c.time t (.inl i') j'

/-- Basic within-panel conditions. -/
structure Basic (t : c.Color) : Prop where
  mono (i : c.Panel) : StrictMono (c.time t i)
  band_lt (i : Leg) (j k) : c.time t (.inl i) j - c.time t (.inl i) k < c.band
  aux (i) : c.time t (.inr i) (1 : Fin 2) - c.time t (.inr i) (0 : Fin 2) < c.auxCap.val

/-- Strict clocks in a given order. -/
structure Strict (l : List Leg) (t : c.Color) : Prop where
  basic : c.Basic t
  pairwise : l.Pairwise (c.Before t)

/-- Leg clock spread strictly below `b`. -/
def Spread (b : ℝ) (t : c.Color) : Prop :=
  ∀ i j i' j', c.time t (.inl i) j - c.time t (.inl i') j' < b

/-- Chamber for donor `p`. -/
structure Chamber (p : ℕ) (f : Fold Leg) (t : c.Color) : Prop where
  strict : c.Strict f.order (c.fold p f t)
  spread : c.Spread (Real.log p) (c.fold p f t)

/-- Lengths (`P` column). -/
def len (t : c.Color) : c.Jump → ℝ := fun j ↦ Real.exp (t j)

/-- Rational lengths. -/
def RatLen (t : c.Color) : Prop :=
  ∀ j, ∃ r : ℚ, (r : ℝ) = c.len t j

/-- Polarization map (`face:projection`). -/
def polar {C : Type*} [Fintype C] (cols : C → c.Color) :
    (C → ℝ) →ₗ[ℝ] (c.Jump → ℝ) where
  toFun w j := ∑ a, w a * c.len (cols a) j
  map_add' := by
    intro x y
    ext
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' := by
    intro x y
    ext
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]

/-- Onset speeds. -/
def speed (t : c.Color) : c.Panel → ℝ :=
  fun i ↦ (c.len t (c.onset i))⁻¹

/-- Speeds after folding. -/
def foldSpeed (p : ℕ) (f : Fold Leg) (w : c.Panel → ℝ) : c.Panel → ℝ :=
  fun i ↦ w i * (p : ℝ) ^ (c.extend f.turn i)

/-- Strict panel speed conditions of native boxes (`w` already folded). -/
structure Native (p : ℕ) (l : List Leg) (w : c.Panel → ℝ) : Prop where
  pos : ∀ i, 0 < w i
  pairwise : l.Pairwise fun i i' ↦ w (.inl i') < w (.inl i)
  ratio : ∀ i i', w (.inl i') < p * w (.inl i)

variable [Fintype Leg]

/-- Reference volume. After a fold `f` use references `r - f.lag p`. -/
def vol (r : Leg → ℝ) : ℝ := ∏ i : Leg, Real.exp (r i) ^ c.dim (.inl i)

/-- Contact volume coefficient (`detec:kappa`). -/
def kappa (r : Leg → ℝ) (w : c.Panel → ℝ) : ℝ :=
  (∏ i, (w i)⁻¹ ^ c.dim i) / (c.totalDim.factorial * c.vol r)

end ClockData

end OAI.NumberTheory.Langlands.LatticeModifications
