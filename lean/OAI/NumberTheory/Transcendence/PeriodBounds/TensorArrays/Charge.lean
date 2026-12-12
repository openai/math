module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.FiniteVolumes
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Basic
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeOperations

/-!
# Charge and literals

* A sum of m pure kernels with an operator norm budget.
* The price allowance (base cost controlled by radius times log count;
  plus the signed log scale, which needn't be positive).
* Solution action and variable-to-variable literal.
* Interpretation of Tablet families.

Based on Schanuel.Presentation.ColumnCost, Schanuel.Presentation.Representative, Schanuel.Presentation.ArrowLaws + PadicSchanuel counterpart,
PeriodBounds.OperatorBounds.LatticeOperations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor Filter Topology Matrix
open scoped Classical

/-- Local product with a joint operator norm bound. -/
structure Fleck (f : ValuationType) (a b : PortLayout) (E : Matrix b.port a.port ℂ) (L : ℝ) : Prop where
  pure : (b.net.prod a.net).Pure (vec E)
  onOp : f.On E L

/-- Site operation implemented with m terms.
(The operation on columns of a generator is commonly written as a transpose:
`g.mat = g'.mat * E`, with `E` going *from* the ports for g *to* those for g'.) -/
def Speckle (f : ValuationType) (a b : PortLayout) (E : Matrix b.port a.port ℂ)
    (m : ℕ) (L : ℝ) : Prop :=
  ∃ es : Fin m → Matrix b.port a.port ℂ, (∀ i, Fleck f a b (es i) L) ∧ ∑ i, es i = E

variable {X Y : Type}

/-- Expense allowance at the normalized bound L=1. -/
def fuel (t : ℝ) (a b : PortLayout) (m : ℕ) : ℝ :=
  (2 * max a.rad b.rad + t) * Real.logb 2 m

def charge (t : ℝ) (a b : PortLayout) (m : ℕ) (L : ℝ) : ℝ :=
  2 * fuel t a b m + t * Real.log L

/-- A zero or a scalar copy block. -/
inductive Tint (f : ValuationType) (L : ℝ) :
    {A B : Type} → Gen A → Gen B → Matrix B A ℂ → Prop
  | zero {A B : Type} (g : Gen A) (h : Gen B) : Tint f L g h 0
  | copy {A : Type} [DecidableEq A] (g : Gen A) (c : ℂ) (hc : f.v c ≤ L) :
      Tint f L g g (c • 1)

/-- More generally, variable transfer realized by a local product. -/
def Coat (f : ValuationType) (L : ℝ) {A B : Type} [Fintype A] (g : Gen A) (h : Gen B)
    (W : Matrix B A ℂ) : Prop :=
  ∃ E, Fleck f g.portLayout h.portLayout E L ∧ h.mat * E = W * g.mat

namespace Clay

def Tinted (a b : Clay) (W : Matrix b.Var a.Var ℂ) (f : ValuationType) (L : ℝ) :=
  ∀ i j, Tint f L (a.g i) (b.g j) (W.submatrix (Sigma.mk j) (Sigma.mk i))

def Coated (a b : Clay) (W : Matrix b.Var a.Var ℂ) (f : ValuationType) (L : ℝ) :=
  ∀ i j, Coat f L (a.g i) (b.g j) (W.submatrix (Sigma.mk j) (Sigma.mk i))

end Clay

namespace Tablet

variable (p : Tablet X) (q : Tablet Y) [Fintype X]

def Pass (M : Matrix Y X ℂ) (W : Matrix q.clay.Var p.clay.Var ℂ) : Prop :=
  ∀ ⦃v x⦄, p.Sol v x → q.Sol (W *ᵥ v) (M *ᵥ x)

def Literal (M : Matrix Y X ℂ) (f : ValuationType) (L : ℝ) : Prop :=
  ∃ W, p.clay.Tinted q.clay W f L ∧ p.Pass q M W

def Colored (M : Matrix Y X ℂ) (f : ValuationType) (L : ℝ) : Prop :=
  ∃ W, p.clay.Coated q.clay W f L ∧ p.Pass q M W

end Tablet

variable {ι : Type}

def Tray.lat (C : PriceSystem ι) {d : Bulk ι} {X : Frame ι} {p}
    (t : Tray C.mood d X p) : AmbientLattice C d X :=
  t.scroll.lat C

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
