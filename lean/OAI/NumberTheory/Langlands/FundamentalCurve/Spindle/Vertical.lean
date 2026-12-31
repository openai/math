module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.ReelEnd
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Marker
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PrintLinear
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AudienceCells

/-!
# Vertical proof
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

variable [LengthComplete D]
variable [Fintype Λ] [TopologicalSpace Λ] [DiscreteTopology Λ] [MeasurableSpace Λ] [BorelSpace Λ]
open _root_.MeasureTheory Reactor
variable [U.CI] [Axial S] [EnergyTheory.{0}] [LimAPI.{0,0,0}]

variable [Space C] [Space D] [TensorMeasured D]

lemma promise (h : p.hub.Linear) : p.Promise := by
  refine ⟨p.diorama,rfl,⟨p.finished,p.ledger_valid,p.cal,p.shows,?_,p.salaried⟩,p.ready,p.cell,rfl⟩
  exact p.exhibit.land_lin h

end Camera.Harbor

theorem vertical [EnergyTheory.{0}] [LimAPI.{0,0,0}] : ReelEnd := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ q l
  let : TopologicalSpace T := ⊥
  let : DiscreteTopology T := ⟨rfl⟩
  let : BorelSpace T := by infer_instance
  exact Camera.Harbor.promise q l

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
