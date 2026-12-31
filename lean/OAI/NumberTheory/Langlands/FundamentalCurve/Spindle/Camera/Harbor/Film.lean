module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.LimAPI.LimAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.BeamLimits

/-!
# Film relaxed on grade output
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
attribute [local instance_reducible] Sheet.col
open Entangle Filter Topology
variable {I : Type} {U : UFrame I} {Λ : Type} {H : S.Horizons}

variable {w : Tree} {J : Type} [Fintype J]

variable {D : Ac.{0}} [Abel D] [Measured D] [Tensor D]
namespace Camera.Harbor
variable {a : Camera U Λ H} {Z : D} (p : a.Harbor Z)
variable [U.CI] [LengthComplete D] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

variable (t : Angle M U w) (c : Col)

open scoped Matrix.Norms.Elementwise in
lemma expose : ∃ d, LimAll (p.lim w c) (a.play t.beam c) d ∧
    AX d M.kappa 0 ∧ ∀ A ∈ tests w.channel, d.w A = 0 := by
  apply LimAPI.small (e := a.rentL t.beam c) _ (fun _ => zero_lt_one)
  · exact fun i => (a.dial w c i).etude_ax _ _ _ (a.low_ax t.beam c i)
  · intro A B
    simpa only [one_mul] using Form.tendsto_iff.mp (a.e_cold t.beam c) A B
  · intro A hA
    simp only [one_mul]
    refine (a.w_cold t.beam c hA).congr fun i => congrArg _ ?_
    exact ((a.dial w c i).etude_w _ _ _ hA).symm

def film : Chart (Studio.cut Z w c) w.channel := (p.expose t c).choose

lemma all : LimAll (p.lim w c) (a.play t.beam c) (p.film t c) :=
  (p.expose t c).choose_spec.1

lemma ax : AX (p.film t c) M.kappa 0 := (p.expose t c).choose_spec.2.1

lemma zero {A} (h : A ∈ tests w.channel) : (p.film t c).w A = 0 :=
  (p.expose t c).choose_spec.2.2 A h

variable {c}

abbrev lift (x : a.cord w c) := Got (p.lim w c) (a.play t.beam c) (p.film t c) x

end Camera.Harbor

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
