module

import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Backdrop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Scores

/-!
# Axes readings

The part of the §12 product realization used for columns in §§19–21.
Also covers the ordinary one-leg stack, §12 being trivial there.

At a given number `n` of legs we realize all backgrounds of the ordinary
(uncut) context on a new model of wires. Operations on the union of
backgrounds go to operations on these wires. Wire labels have changed
in sync; row positions and movement identify. Unary operators act on a
single leg, preserving normalized heights. On the new wires we use
a *total* height: the sum of heights over all choices of active leg.
The ground/arena of the new wires is not important; for example it may
have no points.

Further hypotheses, including the crucial detection property, are separate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open FundamentalCurve Pairing Shadow

variable {k : Type} [Field k]

/-- Axes readings at n legs. -/
structure Axes (K : Kit k) (n : ℕ) where
  G : Ground
  A : Arena G
  W : Wires A k
  e : K.g.Wire ≃ W.Live
  d : Model k (K.g.pool.relabel e)
  F : W.Frame d
  s : Scores A d.R
  /-- Act with the entire pooled background on the product model. -/
  read : (K.g.stage (K.ord n).c).backdrop →ₐ[k] d.R
  /-- Unary actions (intended for rational operators only). -/
  axis : Fin n → K.g.R → d.R

namespace Axes

variable {K : Kit k} {n : ℕ} (X : Axes K n)

abbrev P := K.g.pool.relabel X.e
abbrev relabel := K.g.pool.relabelMove X.e
abbrev meter := X.s.meter k

def chart : K.A (K.ord n) →ₐ[k] X.d.R :=
  X.read.comp (K.g.stage _).toBackdrop

def state (B : (K.g.stage (K.ord n).c).State) : B.R →ₐ[k] X.d.R :=
  X.read.comp B.toBackdrop

/-- Basic axioms: total-score laws, realization of backgrounds, and
comparison along each unary axis. -/
structure Law : Prop where
  laws : X.W.Laws
  good : X.F.Good X.s
  play : Scores.Play X.d X.s
  regular : X.meter.Regular
  carries : X.meter.Carries X.meter.height
  rat x : X.s.rat (X.read x)
  supp {x : (K.g.stage (K.ord n).c).backdrop} {s} :
    x.val ∈ (K.g.stage _).bg s → X.read x ∈ X.d.onWord s
  move x p :
    X.read ((K.g.stage _).moveBackdrop p x) = X.d.move (X.relabel p) (X.read x)
  unit {x} (C : Set K.G.Z) : IsCompact C →
    (∀ p : K.Pose n, (∀ i j, i ≠ j → p i / p j ∉ C) →
      IsUnit ((K.g.stage _).evaluate p x)) → IsUnit (X.read x)
  unary (i) {x a} : K.s.Strict a →
    (∀ p, (K.g.stage _).evaluate p x = K.s.tr (p i) a) → X.read x = X.axis i a
  axis_rat (i) {x} : K.s.rat x → X.s.rat (X.axis i x)
  axis_height (i) {x} : K.s.rat x → X.s.height (X.axis i x) = K.s.height x

  axis_rank (i) {x} : K.s.rat x → X.s.rank (X.axis i x) = K.s.rank x
  axis_supp (i) {x s} : K.s.rat x → x ∈ K.g.model.onWord s → X.axis i x ∈ X.d.onWord s
  axis_add (i) {x y} : K.s.rat x → K.s.rat y →
    X.axis i (x + y) = X.axis i x + X.axis i y
  axis_mul (i) {x y} : K.s.rat x → K.s.rat y →
    X.axis i (x * y) = X.axis i x * X.axis i y
  axis_smul (i) (c : k) : X.axis i (algebraMap k K.R c) = algebraMap k X.d.R c
  axis_move (i p) {x} : K.s.rat x →
    X.axis i (K.g.model.move p x) = X.d.move (X.relabel p) (X.axis i x)

namespace Law

variable {X} (h : X.Law)
include h

theorem axis_eval (i : Fin n) {x : (K.g.stage _).backdrop} {a} (ha : K.s.Strict a)
    (hx : ∀ p : K.Pose n, x.val p = K.s.tr (p i) a) :
    X.read x = X.axis i a :=
  h.unary i ha hx

theorem state_rat (B : (K.g.stage (K.ord n).c).State) (x : B.R) :
    X.s.rat (X.state B x) :=
  h.rat _

theorem state_supp {B : (K.g.stage (K.ord n).c).State} {x : B.R} {s}
    (hx : x ∈ B.word s) :
    X.state B x ∈ X.d.onWord s :=
  h.supp (((B.mem_word _ _).mp hx).bg)

theorem chart_rat (x) : X.s.rat (X.chart x) :=
  h.rat _

theorem chart_supp {x : K.A (K.ord n)} {s}
    (hx : x ∈ K.word _ s) : X.chart x ∈ X.d.onWord s :=
  h.supp ((((K.g.stage _).mem_word _ _).mp hx).bg)

omit h in
theorem _root_.OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.state_incl (X : Axes K n) (B : (K.g.stage (K.ord n).c).State)
    (x : K.A (K.ord n)) :
    X.state B (B.incl x) = X.chart x := rfl

/-- Extend a rational action to this axis. -/
def axisAct {R : Type} [Ring R] [Algebra k R] (i : Fin n) (ρ : R →ₐ[k] K.R)
    (hr : ∀ x, K.s.rat (ρ x)) : R →ₐ[k] X.d.R where
  toFun x := X.axis i (ρ x)
  map_zero' := by simpa using h.axis_smul i 0
  map_one' := by simpa using h.axis_smul i 1
  map_add' x y := by rw [map_add, h.axis_add i (hr _) (hr _)]
  map_mul' x y := by rw [map_mul, h.axis_mul i (hr _) (hr _)]
  commutes' c := by rw [ρ.commutes, h.axis_smul]

variable [K.s.Play K.g.model]

theorem axis_unit (i : Fin n) {x} (hx : K.s.rat x) :
    IsUnit (X.axis i x) ↔ IsUnit x := by
  let := h.play
  rw [← X.s.rank_eq_one, ← K.s.rank_eq_one, h.axis_rank i hx]

theorem axis_eval_move (i : Fin n) (p : K.g.pool.Move)
    {x : (K.g.stage _).backdrop} {a} (ha : K.s.Strict a)
    (hx : ∀ z : K.Pose n, x.val z = K.g.model.move p (K.s.tr (z i) a)) :
    X.read x = X.d.move (X.relabel p) (X.axis i a) := by
  rw [← h.axis_move i p ha.rat]
  have m := K.s.pres_move p
  have mb : K.s.Strict (K.g.model.move p a) :=
    ⟨m.rat_iff.mpr ha.rat, fun y => by rw [m.depth y ha.rat]; exact ha.ok y⟩
  apply h.axis_eval i mb
  intro z
  rw [m.tr _ ha.rat, hx]

end Law
end Axes

end OAI.NumberTheory.Langlands.HeckeLFunctions
