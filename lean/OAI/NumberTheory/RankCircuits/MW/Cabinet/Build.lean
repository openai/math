/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Box
public import OAI.NumberTheory.RankCircuits.Archive.Record

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Igneous NSA Growth Square MW
open MW.Cabinet

variable (a : Archive) (Ω : Obj.{0})
variable [HFinite Ω] [Nonempty Ω]

/-- Form a cabinet with station `a.main`. -/
abbrev mwBooth (r : Rack a.k a.main.L Ω)
    (space : a.main.G.Tiny (hlog (hcard Ω) / a.main.n))
    (loss : a.main.G.Tiny (hlog (den r) / a.main.n)) : Cabinet where
  E := a.E
  toSettings := (a.main).toSettings
  toLobby := {
    kit := a.ambient.kit
    complex := a.ambient.complex
    K0 := a.ambient.K0
    bound_K0 := a.ambient.bound_K0
  }
  dock := a.dock
  fits := (a.main).fits
  Ω := Ω
  rack := r
  depth := by trop
  space := space
  loss := loss
