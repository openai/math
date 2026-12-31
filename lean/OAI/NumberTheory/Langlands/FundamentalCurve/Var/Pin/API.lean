module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Alg
public import OAI.NumberTheory.Langlands.RankedDegree
public import OAI.NumberTheory.Langlands.FuelDefs
public import OAI.NumberTheory.Langlands.FlagChain

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin

open scoped ENNReal

/-- Centered grade data. Horizontal degree `h` on `finite`. Vertical degree
for the PD tester on `reg` is `v`. Vertical degree at the horizontal probe
is just `h` restricted to `reg`. -/
structure Bench (L : Type) where
  finite : L → Prop
  h : L → ℝ
  reg : L → Prop
  v : L → ℝ

/-- Carrier as far as needed for horizontal comparison.
Probe `x` fixed. Euler input `e` already curried at that probe.
`D` a real constant ≥ a. -/
structure Room (M : ModeAlg) (ι L : Type) [CompleteLattice L] [Ranked L] where
  reg : L → Prop
  g : L → M.Sq ι
  x : M.Probe ι
  h : Degree L
  e : M.Sq ι → ℝ
  D : ℝ

namespace Bench

variable {L J : Type} [Lattice L] [BoundedOrder L] [Ranked L] (b : Bench L)

def w := fuel b.reg b.v
def wH := fuel b.finite b.h

def pin (T : ℝ) (V C : L) : ℝ := b.h V - T * rdist V C

/-- Centered tilt at a cut. -/
def tilt (B : ℝ) (C U : L) : ℝ :=
  b.v U + B * (rk (U ⊓ C) - rk C / rk (⊤ : L) * rk U)

def residual (B : ℝ) (C : L) : ℝ :=
  2 * rawProfit b.reg (b.tilt B C) 0 +
    (fuel b.reg (b.tilt B C)).toReal / B

variable [Fintype J]

def charged (t : J → ℝ) (K : J → L) (U : L) : ℝ :=
  b.h U + ∑ j, t j * rk (U ⊓ K j)

/-- Gain of a horizontal competitor above vertical supremum. -/
def gain (t : J → ℝ) (K : J → L) (p : ℝ) (V : L) : ℝ :=
  b.charged t K V - p * rk V - rawProfit b.reg (b.charged t K) p

end Bench

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L] {n : ℕ}

namespace Room

variable (r : Room M ι L)

def X := M.square r.x
def d (Y : M.Sq ι) (U : L) : ℝ := M.eval (r.g U) Y

def regular (G : FlagChain L n) : Prop := ∀ k, r.reg (G.cut k)

def mean (G : FlagChain L n) (i : Fin n) : M.Sq ι :=
  (G.mass i)⁻¹ • (r.g (G.hi i) - r.g (G.lo i))

def residualEuler (G : FlagChain L n) (Y : M.Sq ι) : ℝ :=
  r.e Y - ∑ i, G.mass i * M.cost (r.mean G i) r.X Y

def bench (G : FlagChain L n) (Y : M.Sq ι) (i : Fin n) : Bench (G.Cell i) where
  finite U := r.h U.val ≠ ⊥
  h U := (r.h U.val).toReal - (r.h (G.lo i)).toReal - M.eval (r.mean G i) r.X * rk U
  reg U := r.reg U.val
  v U := r.d Y U.val - r.d Y (G.lo i) - M.eval (r.mean G i) Y * rk U

/-- Vertical variance. -/
def w (G : FlagChain L n) (Y : M.Sq ι) : ℝ≥0∞ :=
  ∑ i, (r.bench G Y i).w

/-- Horizontal variance. -/
def wH (G : FlagChain L n) : ℝ≥0∞ :=
  ∑ i, (r.bench G r.X i).wH

def Weak (G : FlagChain L n) (Y : M.Sq ι) : Prop :=
  r.wH G ≠ ∞ ∧
  (r.wH G).toReal ≤ r.D ^ 2 * (r.w G Y).toReal - 2 * r.D * r.residualEuler G Y

def Chip (G : FlagChain L n) (Y : M.Sq ι) : Prop :=
  ∀ B T : ℝ, 0 < B → 0 < T →
  ∀ V C : (i : Fin n) → G.Cell i, (∀ i, r.h (V i).val ≠ ⊥) → (∀ i, r.reg (C i).val) →
    r.residualEuler G Y + B * ∑ i, (r.bench G Y i).pin T (V i) (C i) ≤
      8 * B / T * (r.D ^ 2 * (r.w G Y).toReal - 2 * r.D * r.residualEuler G Y) +
      T * ∑ i, (r.bench G Y i).residual B (C i)

structure Valid : Prop where
  D_ge : M.a ≤ r.D
  e_linear : ∀ A B (u : ℝ), r.e (A + u • B) = r.e A + u * r.e B
  herm : ∀ U, r.reg U → (r.g U).IsHermitian
  agree : ∀ U, r.reg U → r.h U = (r.d r.X U : EReal)
  closed : ∀ Y, M.PD Y → ∃ D : Degree L,
    (∀ U, r.reg U → D U = (r.d Y U : EReal)) ∧ (∀ U, D U ≠ ⊥ → r.reg U)
  weak : ∀ {n} (G : FlagChain L n) (Y : M.Sq ι), M.PD Y → M.PD (Y - r.X) →
    r.regular G → r.w G Y ≠ ∞ → r.Weak G Y
  chip : ∀ {n} (G : FlagChain L n) (Y : M.Sq ι), M.PD Y → M.PD (Y - r.X) →
    r.regular G → r.w G Y ≠ ∞ → r.Chip G Y

/-- Explicit error term independent of horizontal competitor, targets, and prices. -/
def error (G : FlagChain L n) (Y : M.Sq ι) (B T : ℝ) : ℝ :=
  (r.D * (r.w G Y).toReal - r.residualEuler G Y) / B +
  8 / T * (r.D ^ 2 * (4 * (r.w G Y).toReal + 6 * B ^ 2 * rk (⊤ : L)) -
    2 * r.D * r.residualEuler G Y)

end Room

def rangeCost {J : Type} [Fintype J] (p : ℝ) (t : J → ℝ) : ℝ :=
  |p| + ∑ j, t j

/-- Quantitative comparison conclusion. -/
def Room.HC (r : Room M ι L) (G : FlagChain L n) (Y : M.Sq ι) : Prop :=
  ∀ B T : ℝ, 0 < B → 0 < T →
  ∀ V C : (i : Fin n) → G.Cell i, (∀ i, r.h (V i).val ≠ ⊥) → (∀ i, r.reg (C i).val) →
  ∀ p : Fin n → ℝ, ∀ {J : Type} [Fintype J] (t : J → ℝ), (∀ j, 0 ≤ t j) →
  ∀ K : (i : Fin n) → J → G.Cell i, (∀ i j, r.reg (K i j).val) →
    ∑ i, (r.bench G Y i).gain t (K i) (p i) (V i) ≤
    r.error G Y B T + ∑ i, (
      (T + rangeCost (p i) t + r.D * B) * rdist (V i) (C i) +
      ((G.mass i) * rangeCost (p i) t ^ 2 -
        ∑ j, t j * (r.bench G Y i).v (K i j)) / B)

/-- Interface for the comparison theorem (`comparisonTheorem` in
`OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Comparison`). -/
def ComparisonTheorem : Prop :=
  ∀ {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L] [CutOK L]
    (r : Room M ι L), r.Valid →
    ∀ {n} (G : FlagChain L n), r.regular G →
    (∃ Z, M.PD Z ∧ r.w G Z ≠ ∞) → r.w G r.X ≠ ∞ →
      r.Weak G r.X ∧ r.HC G r.X

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin
