module

public import OAI.NumberTheory.Langlands.Weight.RankedWeight

/-!
# Windows and their grades

We axiomatize a family of ranked lattices at positive real widths; an element
is to be thought of as a subobject on a window. In the BT example there is
also a window start point along an axis; we always translate the layer back to zero.
The `layer` operator encodes passing to a narrower window. We normalize the rank
by dividing lengths by width; thus top has rank equal to system mass, independently
of width.

This language is used in Paper 7 (`lem:smooth`, `lem:copies`, `sec:transfer`).
It supports grading in quotient windows without requiring a realization
of all widths in a single BT lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

universe u

/-- A bundled ranked complete lattice. We use `rdist` to refer to the rank
metric, not `dist` (there could be other metrics on the underlying type). -/
structure CutBox where
  carrier : Type u
  [instCompleteLattice : CompleteLattice carrier]
  [instRanked : Ranked carrier]
  [instCutOK : CutOK carrier]

attribute [instance] CutBox.instCompleteLattice CutBox.instRanked CutBox.instCutOK
instance : CoeSort (CutBox.{u}) (Type u) := ⟨CutBox.carrier⟩

/-- The layer of width `v` at offset `a` fits within width `w`. -/
structure Fits (w : PosReal) (a : ℝ) (v : PosReal) : Prop where
  nonneg : 0 ≤ a
  end_le : a + v ≤ w

/-- A family of windows with grading.
Only the values of `layer` satisfying `Fits` matter, so one may
fill in arbitrary values elsewhere. In `pref`, depths below zero and above
the width are clipped by convention. -/
structure GradeSys where
  win : PosReal → CutBox.{u}
  mass : ℝ
  rk_top (w : PosReal) : rk (⊤ : win w) = mass
  pref (w : PosReal) : ℝ → win w
  pref_mono (w : PosReal) : Monotone (pref w)
  pref_zero (w : PosReal) : pref w 0 = ⊥
  pref_full (w : PosReal) : pref w w = ⊤
  layer {w : PosReal} (a : ℝ) (v : PosReal) : win w → win v
  layer_top {w a v} (h : Fits w a v) : layer a v (⊤ : win w) = ⊤
  layer_mono {w a v} (h : Fits w a v) :
    Monotone (layer (w := w) a v)
  layer_refl {w : PosReal} (x : win w) : layer 0 w x = x
  layer_layer {w a v b u} (h : Fits w a v) (h' : Fits v b u) (x : win w) :
    layer b u (layer a v x) = layer (a + b) u x
  layer_anti {w a b v} (h : Fits w a v) (h' : Fits w b v)
    (hab : a ≤ b) (x : win w) : layer b v x ≤ layer a v x
  len_layer {w a v} (h : Fits w a v) (x : win w) :
    v.val * rk (layer a v x) =
      w.val * (rk (x ⊓ pref w (a + v)) - rk (x ⊓ pref w a))

attribute [simp] GradeSys.pref_zero GradeSys.pref_full GradeSys.layer_refl

/-- A family preserved on every layer, e.g. a solar rectangle. -/
def GradeSys.Rect (S : GradeSys) (c : ∀ w, S.win w) : Prop :=
  ∀ ⦃w a v⦄, Fits w a v → S.layer a v (c w) = c v

end OAI.NumberTheory.Langlands
