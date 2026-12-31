module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.FilmStudio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.Harbor.Exhibit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Diorama
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.HubSpace

/-!
# Vertical promise remaining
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

variable [MeasurableSpace Λ] [Space C] [Space D]

def Promise :=
  ∃ d : Diorama M Λ a.X Z, d.s = p.studio ∧ d.Valid U a.τ ∧
    p.exhibit.Ready a.τ d.Free d.s.Bid ∧
    p.exhibit.cell = d.l.cell ∧ p.exhibit.land = d.land

end Camera.Harbor

def ReelEnd [EnergyTheory.{0}] [LimAPI.{0,0,0}] : Prop :=
  ∀ {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
    {S : Stage M N C}
    [Measured C] [LengthComplete C]
    [Abel N] [Measured N] [TensorMeasured C] [Booth S]
    [TensorMeasured N]
    {I : Type} {U : UFrame I} [U.CI] {Λ : Type} [Fintype Λ] [MeasurableSpace Λ]
    [MeasurableSingletonClass Λ] {H : S.Horizons}
    [Axial S]
    {D : Ac.{0}} [Abel D] [Measured D] [Tensor D] [LengthComplete D] [TensorMeasured D]
    [Space C] [Space D]
    {a : Camera U Λ H} {Z : D} (p : a.Harbor Z),
    p.hub.Linear → p.Promise

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
