module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Box
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Activation
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.ThetaActivation

/-!
# Hodge grid

Statement, *Arithmetic estimates* Theorem G.9 and Corollary G.11.
Uniform coefficients in the grid existence. We also include
the *p-adic Schanuel* low row bound.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

open Set LimitStates

variable [Digit] [Arena.Facts]

/-- Coefficient in orbit speed bound. -/
def speed (N : ℕ) : ℕ → ℝ := speedFor (CuspComparison.bound .unit) N

/-- Uniform localization bond. -/
def bond (N : ℕ) : Bond := bondFor (CuspComparison.bound .unit) N

/-- Uniform bound on X along the low row. -/
def bound (N : ℕ) : ℝ := boundFor (CuspComparison.bound .unit) N

variable {α : Type} {B : Batch α} {t : Therm}

/-- Restriction preserves all structure on this interval. -/
structure Preserved {I : Type} [Finite I] (a b : FullBand B t I) (J : α → Region) : Prop where
  le : a ≤ b
  local_pair {x y} : x ∈ Icc a b → y ∈ Icc a b → x.Local y
  focus {x y} : x ∈ Icc a b → y ∈ Icc a b →
    x.Focus y (fun i => (J i).all I)

/-- Preservation on the grid interval and all finite powers, even on
the full interval between product endpoints. -/
structure PreservedMany (a b : ComplexBand B t Unit) (J : α → Region) : Prop where
  single : Preserved a b J
  family {I : Type} [Finite I] :
    Preserved (FullBand.cfamily (fun _ : I => a)) (FullBand.cfamily (fun _ : I => b)) J
  within_family {I : Type} [Finite I] (f : I → ComplexBand B t Unit) :
    (∀ i, f i ∈ Icc a b) →
    FullBand.cfamily f ∈ Icc (FullBand.cfamily (fun _ => a)) (FullBand.cfamily (fun _ => b))

/-- A few consequences spelled out. -/
structure Sharp (N : ℕ) (W : Square B t) : Prop where
  saturated {i j} (hi : In N i) (hj : In N j) (h : i ≤ j) :
    (W.node i).Saturated (W.node j)
  within_grid {i} (hi : In N i) :
    W.node i ∈ Icc (W.node (bottom N)) (W.node (top N))
  preserved {J : α → Region} {l u} (box : B.Box J l u) (lo : l ≤ -radius N) (hi : radius N ≤ u) :
    PreservedMany (W.node (bottom N)) (W.node (top N)) J

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid

/-- Hodge grids (any ThermalSequence thermal data). The mark applies simultaneously to
all choices of activations. -/
class Hodge : Prop extends OriginalSpaceLaws where
  apparatus : Arena.Facts
  matching [Digit] : Vec.Matches Vec.gauge
  activation [Digit] {α : Type} (Z : ThermalSequence α) :
    ∃ a : Activation Z.B, a.ActivatedSeed Z.K
  produce [Digit] {α : Type} (Z : ThermalSequence α) {P} (hP : Vec.Matches P)
    (t : Therm) (hw : 0 < t.width)
    (hl : 0 < t.l) (hu : t.u < 1) (N) (hn : 1 ≤ N) :
    ∃ W : Square Z.B t,
      HodgeGridData P Z.K N (speed N) W ∧
      All Z.K N (speed N) (bond N) W ∧
      Clear P N W (bound N) ∧
      ∀ a : Activation Z.B, a.ActivatedSeed Z.K → a.Mark W
  sharpen [Digit] {α : Type} (Z : ThermalSequence α) {t : Therm} {a : Activation Z.B}
    (h : a.ActivatedSeed Z.K) {P} (hP : Vec.Matches P) {N speeds} {W : Square Z.B t}
    (core : Core P Z.K N speeds W) (mark : a.Mark W) :
    Built P Z.K N speeds W ∧
    (W.node (0,0)).StepAt 0 ∧ Sharp N W

attribute [instance] Hodge.apparatus

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid
