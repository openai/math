module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Torch
public import OAI.NumberTheory.Langlands.Cuts.Coh

/-! # Raw frame of a Prism -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory
open scoped Ac

abbrev Route.D (R : Route) := (R.Q 0).heart R.f
abbrev Route.H (R : Route) := (R.Q 0).H R.f

namespace Prism

variable {R : Route} {T : (R.X 0).Act} (g : Prism R T)

def frame : Frame (R.H T) g.x.J where
  X := R.H g.X
  Z := R.H g.K
  z := (R.Q 0).Hmap R.f g.κ
  h := (R.Q 0).Hmap R.f g.h
  e j := (R.Q 0).Hmap R.f (g.x.p.proj j ≫ g.x.p.incl j)

def code : Set (g.x.J → Bool) := {a | g.x.signs.ok a}

end Prism

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
