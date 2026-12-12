module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSNode
import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSDisk
public import OAI.NumberTheory.Transcendence.Geo.Katz.DiskSpec
public import OAI.NumberTheory.Transcendence.Geo.Log.EvalSpec
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison

/-!
# Static comparison on fibers and final assembly

For a smooth projective scheme over ℂ, classes in `Cell.F` are
precisely periods of the image filtration on algebraic de Rham
of the scheme. Here we reconcile notations for this fact, supplied
by `Geo.HodgeComparison`.

Hence the line IVHS theorem with the actual Hodge filtration.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS

open AlgebraicGeometry CategoryTheory

open Opposite
open Geo DiffSpace

attribute [local irreducible]
  derived derivedF incF
  LogFam.space LogFam.Map.space LogFam.spaceScalar
  Cx.Hom.H Cell.coh

open LogFam

theorem LineTheorem.assemblyStep.{u} [HodgeComparison] [DiskTheorem] [EvalFacts] :
    LineTheorem.{u} := by
  apply variation
  intro Y sm pr
  refine ⟨fun p n => Cell.injective_Ninc (.id ℂ) n p Y, ?_⟩
  intro p n x
  obtain ⟨x, rfl⟩ := (Full.single Y n).surjective x
  rw [period_apply, LinearEquiv.symm_apply_apply, Cell.period_mem_F_iff,
    Cell.projective_mem_FD (.id ℂ), Cell.singleD_fromN]
  exact exists_congr fun _ => (qiso_dRunit (.id ℂ) Y n).injective.eq_iff

end OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS
