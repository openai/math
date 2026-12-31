module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Grid
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Moving signals and a uniform tuning condition
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open CategoryTheory.Langlands

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

open Filter Topology

variable {I : Type} (U : UFrame I)

variable (M I) in
/-- Motion of word rows independent of the real coordinates. -/
structure Drift (w : Tree) where
  phase : I → Phase M w
  scale : I → w.pos → ℝ

variable {w : Tree}

structure Drift.Follows (d : Drift M I w) (p : Phase M w) : Prop where
  lim_phase (j) : Tendsto (fun i => (d.phase i j).val) U.f (𝓝 (p j).val)
  lim_scale (j) : Tendsto (fun i => d.scale i j) U.f (𝓝 1)

def Drift.probe (d : Drift M I w) (i : I) (x : w.channel → ℝ) : M.Probe w.channel :=
  fun j => d.scale i j.1 • Phase.probe (d.phase i) x j

def Drift.still (p : Phase M w) : Drift M I w :=
  ⟨fun _ => p, fun _ _ => 1⟩

variable {z : I → C} (l : ∀ i, Sleeve S (z i))
variable (band : ∀ i, (l i).Band)
variable {y : I → C} (g : ∀ i, Grading (z i) (y i) (Fin (l i).n))
variable [Measured C] [TensorExact C] [LengthComplete C]

abbrev Grids (w : Tree) (c : Col) :=
  ∀ i, Grid (screen (l i) w c) (reel (g i) w c)

variable {l g} {c : Col}

def Plays (H : S.Horizons) (b : Grids l g w c) (d : Drift M I w)
    (x : w.channel → ℝ) : Prop :=
  ∀ i, (b i).Sound H (signal (l i) (band i) w (d.probe i x))

variable (l g)

/-- Uniform small positive-degree budget for any grid playing a signal.
Totals required exactly zero. -/
def Tuned (H : S.Horizons) : Prop :=
  ∀ (w c) (p : Phase M w) (x) (d : Drift M I w), d.Follows U p →
    ∀ b : Grids l g w c, Plays band H b d x →
    (∀ i, (b i).d ⊤ = 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, ∀ K, (b i).d K ≤ ε

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
