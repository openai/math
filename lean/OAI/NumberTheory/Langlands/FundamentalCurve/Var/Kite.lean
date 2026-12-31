module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Charged
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.MatrixDefs

/-!
# Certificate criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

/-- Horizontal degrees for every probe, all vertical degrees, Euler pairing. -/
structure Kite (M : ModeAlg) (ι L : Type) [CompleteLattice L] [Ranked L] where
  h : M.Probe ι → Degree L
  reg : L → Prop
  g : L → M.Sq ι
  e : M.Sq ι → M.Sq ι → ℝ

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite

open scoped ENNReal
open Slide

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
variable (K : Kite M ι L) {n : ℕ}


def room (x : M.Probe ι) : Pin.Room M ι L where
  reg := K.reg
  g := K.g
  x := x
  h := K.h x
  e := K.e (M.square x)
  D := M.a

def d (Y : M.Sq ι) (U : L) := M.eval (K.g U) Y

/-- Support estimate. -/
structure Bounded (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  pos (x) : (K.h x).profit (A * ‖x‖^2) = 0
  neg (x) : (K.h x).profit (-(A * ‖x‖^2)) =
    (K.h x).total + A * ‖x‖^2 * rk (⊤ : L)

structure Laws : Prop where
  e_sym (X Y) : K.e X Y = K.e Y X
  e_add (X Y Z) : K.e X (Y+Z) = K.e X Y + K.e X Z
  e_smul (X Y) (r : ℝ) : K.e X (r • Y) = r * K.e X Y
  herm {U} : K.reg U → (K.g U).IsHermitian
  bot : K.reg ⊥
  top : K.reg ⊤
  agree (x) {U} : K.reg U → K.h x U = K.d (M.square x) U
  closed {Y} : M.PD Y → ∃ D : Degree L,
    (∀ U, K.reg U → D U = (K.d Y U : EReal)) ∧ (∀ U, D U ≠ ⊥ → K.reg U)

variable (G : FlagChain L n)

def regular : Prop := ∀ j, K.reg (G.cut j)

def mean (i) := (K.room 0).mean G i

def slope (Y) (i) := M.eval (K.mean G i) Y

def cell (Y) (i) (U : G.Cell i) := K.d Y U.val - K.d Y (G.lo i)

def total (Y) (i) := K.cell G Y i ⊤

def W (x : M.Probe ι) : Price n → ℝ := G.pressure (K.h x)

variable (Y : M.Sq ι) (B : ℝ) (C : ∀ i, G.Cell i)

/-- Calls on each charged vertical cell. -/
def call (i : Fin n) : ℝ → ℝ :=
  rawProfit (fun U : G.Cell i => K.reg U.val)
    (fun U => K.cell G Y i U + B * rk (U ⊓ C i))

/-- Value for a competitor: cell profit less ℓ/2 times distance. -/
def fee (i : Fin n) (x : M.Probe ι) (s ℓ : ℝ) (U : G.Cell i) :=
  (K.h x U.val).toReal - (K.h x (G.lo i)).toReal - s * rk U - ℓ/2 * rdist U (C i)

def pin (i : Fin n) (x : M.Probe ι) (s ℓ : ℝ) : ℝ :=
  ⨆ V : {U : G.Cell i // K.h x U.val ≠ ⊥}, K.fee G C i x s ℓ V

def penalty :=
  pinPenalty (K.W G) G.mass (fun i x => K.slope G (M.square x) i)
    B (fun i => rk (C i)) (K.pin G C)

/-- Variation estimate to check on every regular grading, PD vertical test,
nonnegative charge size and regular charging cuts. -/
def Flying (A : ℝ) : Prop :=
  ∀ {n} (G : FlagChain L n), K.regular G →
  ∀ (Y : M.Sq ι), M.PD Y →
  ∀ (B : ℝ), 0 ≤ B →
  ∀ (C : ∀ i, G.Cell i), (∀ i, K.reg (C i).val) →
    Certificate (K.W G)
      (fun v => M.a * M.eval (M.inv Y) (M.square v))
      (fun x => K.e (M.square x) Y)
      (K.total G Y) (K.call G Y B C) A (K.penalty G B C)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite
