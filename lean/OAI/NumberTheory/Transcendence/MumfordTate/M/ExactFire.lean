module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactLampPower
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactLiftPower
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactCellLift
public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtTransportProof

/-!
# Provenance of satellites and their markings
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

open Groups

local notation "qc" => algebraMap ℚ ℂ
local notation "ic" => algebraMap ℤ ℂ
local notation "iq" => algebraMap ℤ ℚ
local notation "cp" => Polynomial.C (R := ℚ)


open AlgebraicGeometry MeasureET ArithKit Site Deep

local notation "ih" => algebraMap ℤ ZHat

variable {B : L.Base} {pp : PP}
  {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {K : IntermediateField ℚ ℂ} [NumberField K]
  {J : Journey B m} {J' : Journey B n}
  {A : Lift B m} {D : Lift B n}

variable [RealizationKit] [Native] [EtCellPBC.{0}] [SmoothGeneric] [Stage.EtScalarMarker]

theorem Fort.Ok.origin (pp : PP) [SysFacts pp]
    {D : Fort B} (o : D.Ok) :
    ∃ L, D.TrueOrigin pp L ∧ Glow L.rho D.S.P.η := by
  obtain ⟨_,w⟩ := o.strong
  obtain ⟨F,h⟩ := exists_agree D.S w.toPrepared
  obtain ⟨L,f,e⟩ := o.cell_lift pp w.toPrepared h
  refine ⟨_,f.origin, glow_dual (ρ := L.rho.comp D.h.loopMap) (fun m _ => ?_)⟩
  rw [e]
  obtain ⟨W,-⟩ := h.lamp w.toPrepared _ w.fortified m
  exact D.h.lamp W

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
