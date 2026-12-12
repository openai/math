module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Disk
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Comparison

/-! # Base change at fibers -/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
open Geo

variable (S : Stage) [DRComparison]
  {K : Type} [Field K] [Algebra ℚ K] (s : K →+* ℂ)

include s

lemma fromN_isBC {x : K} (hx : S.On x) :
    IsBC (RingHom.id K) ((S.atPt x).fromN S.r) :=
  .of_linearEquiv (.ofBijective _
    ((S.atPt x).fromN_bijective s (S.smooth_atPt x hx) _))

variable [NcfFacts]

lemma fiberD_isBC (x : K) (hx : S.On x) : IsBC (S.ev x hx) (S.fiberD x hx) :=
  (S.fromN_isBC s hx).comp (S.fiberN_isBC x hx (S.freeBC _))

lemma placeD_isBC {c : S.Chart} {x t : K} (hx : S.On x) (e : S.At c x t) :
    IsBC (evaluate t) (S.placeD hx e) :=
  (S.fromN_isBC s hx).comp (S.placeN_isBC hx e (S.freeBC _))

lemma specialize_isBC (x : K) (hx : S.On x) :
    IsBC (evaluate x) (S.specialize x hx) :=
  S.placeD_isBC s hx (S.at_aff x)

end OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
