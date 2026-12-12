module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSpectra

/-!
# Monodromy theorem

Clearing exponent denominators and quasi-unipotence.
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH


abbrev complexRes {n : Type} (N : Matrix n n ℚ[X]) :=
  (cuspRes N).map (algebraMap ℚ ℂ)

structure Monodromy : Prop where
  clears {B : L.Base} {n : Type} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℚ[X]} {J : Journey B n}
    (ht : J.Travels) (hr : J.Runs (finiteConn B N)) :
    Clears (complexRes N) (2 * Fintype.card n).factorial
  good {B : L.Base} {n : Type} [Fintype n] [DecidableEq n]
    {N : Matrix n n ℚ[X]} {J : Journey B n}
    (ht : J.Travels) (hr : J.Runs (finiteConn B N))
    (h : Regular (finiteConn B N)) (hn : IsNilpotent (cuspRes N)) :
    J.Good N

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
