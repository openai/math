module

public import OAI.NumberTheory.Transcendence.Geo.An.HolOs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Noetherianity on polydiscs — assembly interface
-/

public section

namespace OAI.NumberTheory.Transcendence.Analytic

class NoethGerms : Prop where
  isNoetherianRing {ι : Type} [Finite ι] (x : ι → ℂ) : IsNoetherianRing (HolOs x)
  maximalIdeal_eq {ι : Type} [Finite ι] (x : ι → ℂ) :
    IsLocalRing.maximalIdeal (HolOs x) =
      Ideal.span (Set.range fun i => holGerm x fun y => y i - x i)

end OAI.NumberTheory.Transcendence.Analytic
