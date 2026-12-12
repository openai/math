module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Bundle
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HD

/-!
# Specialization of relative de Rham cohomology to fibers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
open LogFam Polynomial

attribute [local irreducible] DiffSpace.derived space Map.space spaceScalar DR NcfLine.meet

variable (S : Stage) {c : S.Chart} {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]

def fiberD (x : K) (hx : S.On x) : S.Total →ₛₗ[S.ev x hx] (S.atPt x).HD S.r :=
  ((S.atPt x).fromN S.r).comp (S.fiberN x hx)

/-- Specialize from a chart. -/
def placeD {x t : K} (hx : S.On x) (e : S.At c x t) :
    S.Bundle c →ₛₗ[evaluate t] (S.atPt x).HD S.r :=
  ((S.atPt x).fromN S.r).comp (S.placeN hx e)

/-- Specialize from the affine chart. -/
abbrev «specialize» (x : K) (hx : S.On x) :
    S.Bundle S.C.aff →ₛₗ[evaluate x] (S.atPt x).HD S.r :=
  S.placeD hx (S.at_aff x)

lemma fiberD_rat (c' : S.Lift c) {x t : K} (hx : S.On x) (e : S.At c x t)
    (b : S.Bundle c) :
    S.fiberD x hx (S.rat c' b) = S.placeD hx e b := by
  rw [fiberD, LinearMap.comp_apply, S.fiberN_rat c' hx e]; rfl

lemma change_fiberD {x : K} {y : L} (g : K →+* L) (eq : g x = y)
    (hx : S.On x) (hy : S.On y) (b : S.Total) :
    (S.change g eq).pullD S.r (S.fiberD x hx b) = S.fiberD y hy b := by
  rw [fiberD, LinearMap.comp_apply, Cell.Along.pullD_fromN, ← Cell.Along.pullN_apply,
    S.change_fiberN g eq hx hy]
  rfl

lemma change_placeD {x t : K} {y u : L} (g : K →+* L) (eq : g x = y)
    (hx : S.On x) (hy : S.On y) (e : S.At c x t) (f : S.At c y u) (b : S.Bundle c) :
    (S.change g eq).pullD S.r (S.placeD hx e b) = S.placeD hy f b := by
  rw [placeD, LinearMap.comp_apply, Cell.Along.pullD_fromN, ← Cell.Along.pullN_apply,
    S.change_placeN g eq hx hy e f]
  rfl

lemma change_specialize {x : K} {y : L} (g : K →+* L) (eq : g x = y)
    (hx : S.On x) (hy : S.On y) (b : S.Bundle S.C.aff) :
    (S.change g eq).pullD S.r (S.specialize x hx b) = S.specialize y hy b :=
  S.change_placeD g eq hx hy _ _ b

end OAI.NumberTheory.Transcendence.MumfordTate.M.Stage
