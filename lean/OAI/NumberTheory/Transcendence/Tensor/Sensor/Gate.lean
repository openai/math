module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! # Sensor gates

This is the interface format for a **single-gate** variant of §S
of paper 1. The state (A to C) and memory (W to B) are just matrix
indices. Restrictions correspond to local changes at each port; they
include rectangular restrictions and are not required unitary or even
norm-bounded.

The ideal target has idle and two exchange wires as well as a read
operation. It has no catalyst in this format: a separate linear lift
will convert it to a product of planar shared labels, using an auxiliary
catalyst and wiring. Thus all finite-precision criteria can be formulated
on the gates themselves, independently of the catalyst.

Sizes in this interface are measured in bits (`Real.logb 2`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

structure Ports where
  A : Type
  W : Type
  C : Type
  B : Type
  [finA : Fintype A]
  [finW : Fintype W]
  [finC : Fintype C]
  [finB : Fintype B]

attribute [instance] Ports.finA Ports.finW Ports.finC Ports.finB

abbrev Gate (p : Ports) (K : Type) := Matrix (p.C × p.B) (p.A × p.W) K

abbrev Ports.Index (p : Ports) := (p.C × p.B) × (p.A × p.W)

variable {p q : Ports} {K : Type}

/-- As a vector indexed by the flattened format. -/
def Gate.asFn (T : Gate p K) : p.Index → K := fun i => T i.1 i.2

@[ext] structure Restr (p q : Ports) (K : Type) where
  a : Matrix p.A q.A K
  w : Matrix p.W q.W K
  c : Matrix q.C p.C K
  b : Matrix q.B p.B K

def Restr.act [Semiring K] (g : Restr p q K) (T : Gate p K) : Gate q K :=
  g.c.kronecker g.b * T * g.a.kronecker g.w

/-- Target data. The ideal target reads the state label W ∈ X by
adding it to the query x ∈ X in memory (using `add x W`); also swaps
the two Y-labels, and carries the idle wire. -/
structure Target where
  I : Type
  X : Type
  Y : Type
  Z : Type
  [finI : Fintype I]
  [finX : Fintype X]
  [finY : Fintype Y]
  [finZ : Fintype Z]
  add : X → X → Z
  γ : ℝ
  ν : ℝ
  τ : ℝ
  C : ℝ
  R : ℝ
  L : ℝ

attribute [instance] Target.finI Target.finX Target.finY Target.finZ

namespace Target

variable (t : Target)

abbrev ports : Ports :=
  ⟨t.I × t.X × t.Y, t.X × t.Y, t.I × t.X × t.Y, t.Z × t.Y⟩

open Classical in
def ideal (K : Type) [Zero K] [One K] : Gate t.ports K :=
  Matrix.of fun cb aw =>
    let ((i, w, h), (x, y)) := aw
    if cb = ((i, w, y), (t.add x w, h)) then 1 else 0

def bitI : ℝ := Real.logb 2 (Fintype.card t.I)
def bitX : ℝ := Real.logb 2 (Fintype.card t.X)
def bitY : ℝ := Real.logb 2 (Fintype.card t.Y)
def bitZ : ℝ := Real.logb 2 (Fintype.card t.Z)

def M : ℝ := t.bitX + t.bitY
def N : ℝ := t.bitI + t.M

def rankBudget : ℝ := (2 : ℝ) ^ (t.N + t.M - 1000 * t.R)

/-- Sufficient numerical hypotheses. C is a dimension slack in bits,
R controls all excess prices over the baseline needed in the obstruction,
L controls format sizes in bits. -/
structure Valid : Prop where
  idle : Nonempty t.I
  read : Nonempty t.X
  swap : Nonempty t.Y
  inj_left (w) : Function.Injective (fun x => t.add x w)
  inj_right (x) : Function.Injective (t.add x)
  expansion : t.bitZ ≤ t.bitX + t.C
  slope_pos : 0 < t.γ
  slope : t.γ ≤ 1/10
  cells : 0 ≤ t.ν
  slants : 0 ≤ t.τ
  slack : 10 ≤ t.C
  gap : 1000 * t.C ≤ t.γ * (t.bitX + 2 * t.bitY - t.ν - 2 * t.τ)
  slack_le : t.C ≤ t.R
  excess : t.γ * t.M ≤ t.R
  excess_le : t.R ≤ t.L
  state : t.N ≤ t.L
  catalyst : (Fintype.card t.X : ℝ) ≤ t.L

end Target

/-- Indices in a seam cell: P horizontal, U slant, V vertical. -/
structure CellShape where
  P : Type
  U : Type
  V : Type
  [finP : Fintype P]
  [finU : Fintype U]
  [finV : Fintype V]

attribute [instance] CellShape.finP CellShape.finU CellShape.finV

/-- The network for one cell (eq:S-cell), with memory tuple (b,w). -/
def IsCell [Semiring K] (s : CellShape) (T : Gate p K) : Prop :=
  ∃ (A : p.A → s.P → s.U → K) (C : p.C → s.P → s.U → K)
    (D : s.P → s.P → s.V → K) (E : p.B → p.W → s.U → s.U → s.V → K),
    ∀ c b a w, T (c,b) (a,w) =
      ∑ i, ∑ j, ∑ x, ∑ y, ∑ v, A a i x * C c j y * D i j v * E b w x y v

structure CellBounds (t : Target) {ι : Type} [Fintype ι] (s : ι → CellShape) : Prop where
  count : (Fintype.card ι : ℝ) ≤ (2 : ℝ)^t.ν
  slant (i : ι) : (Fintype.card (s i).U : ℝ) ≤ (2 : ℝ)^t.τ
  vertical (i : ι) : 2 * √t.γ * Real.logb 2 (Fintype.card (s i).V) ≤ t.C
  tag (i : ι) : Real.logb 2 (Fintype.card (s i).V) ≤ t.L
  mass : ∑ i, (Fintype.card (s i).P : ℝ) * Fintype.card (s i).U ≤ (2 : ℝ)^(t.N + t.C)

/-- Terminal seam test. Cell arrays have no height or norm restriction. -/
def Seam [Semiring K] (t : Target) (T : Gate p K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (s : ι → CellShape) (M : ι → Gate p K),
    CellBounds t s ∧ (∀ i, IsCell (s i) (M i)) ∧ T = ∑ i, M i

end OAI.NumberTheory.Transcendence.Tensor.Sensor
