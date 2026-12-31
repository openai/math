module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Mullion
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Tube

/-! # Screened homes at a bare venue -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years

open PIT Supply Stamen

variable {K : Ac.{0}} [Tensor K] {I : Type} {T : Theme I} [Serre.Available.{0}]
    (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records)

abbrev pane := Heart.step U (fun i => (x i).lamp.H)

variable (slits : Set (Scalar (x.pane U).C)) (H : Qty) (s : ℚ)

abbrev picks (v : ((x.stage U).bill F m).seeds.Obj) : Prop :=
  Tube (|s|+1) (((x.stage U).bill F m).grove.grain v.1).width H

def sifted : Set (x.venue U .direct F m).C.Obj :=
  ((x.stage U).bill F m).studio.mullion F.cone .direct (x.pane U) (.id _)
    (x.picks U F m H s) slits

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
