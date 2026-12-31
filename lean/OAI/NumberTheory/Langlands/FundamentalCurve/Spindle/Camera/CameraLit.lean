module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Lit
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.CameraHeat

/-!
# Uniform heat cap; tuning
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]
open Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

namespace Camera
variable (a : Camera U Λ H)

attribute [local instance_reducible] Sheet.col

variable {w : Tree} {c : Col} {d : Drift M I w} {x : w.channel → ℝ}
variable {b : Grids a.r.tray a.G w c}

lemma lit (h : Plays a.band H b d x) (i) : Lit (a.dial w c i) H (a.send d x i) (b i) :=
  ⟨a.lined w c i,h i⟩

theorem tuned : Tuned U a.r.tray a.band a.G H := by
  intro w c p x d hd b h
  refine ⟨fun i => (a.lit h i).top_zero,fun ε he => ?_⟩
  obtain ⟨t,ht,tiny⟩ := Office.clear (a.heat hd c x) (Fintype.card c.pos) he
  filter_upwards [tiny] with i hi
  intro K
  refine ((a.lit h i).cap ((a.thick w c i).safe a.stove.pin _) K ht).trans ?_
  rw [a.size]
  exact EReal.coe_le_coe_iff.mpr hi

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
