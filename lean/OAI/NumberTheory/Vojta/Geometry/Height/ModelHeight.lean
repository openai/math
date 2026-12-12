module

public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import OAI.NumberTheory.Transcendence.Arith.Place.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-!
# Weil heights via models

The height convention of [CV, §2.1]. The finite-place data are a line
bundle model over the integers. The archimedean data are continuous
Hermitian metrics in the usual analytic topology (here described on
the whole complex point space, disjoint union of the spaces for
individual embeddings of the ground number field), conjugation compatible.

Recall `X.Line` uses a choice of basis of the line module at each stalk,
thus trivializes the vector space at each F-point. Coordinates of vectors
and values of local sections here are in this basis. A line isomorphism
is a nowhere-vanishing regular section of the quotient line and acts by
multiplication pointwise. The model order uses a local frame at the
reduction; its value is a lattice basis (a trivialization of the model
line there pulls back to one on the valuation ring). Thus the order is
the additive valuation of the scalar relative to that frame.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}

/-- A proper model carrying a line bundle inducing L. -/
structure LineModel (π : X ⟶ Sp K) (L : X.Line) where
  Y : Scheme.{0}
  base : Y ⟶ Sp (𝓞 K)
  proper : IsProper base
  j : X ⟶ Y
  pb : IsPullback j π base (Sp.map (algebraMap (𝓞 K) K))
  line : Y.Line
  iso : X.Rawˣ
  regular : (L / j.lineMap line).Reg (iso : X.Raw)

attribute [instance] LineModel.proper

/-- Continuous Hermitian metrics. We give the norm of the basis vector,
so the norm of `a` at `x` is `scale x * ‖a‖`. -/
structure HermitianMetric (L : X.Line) where
  scale : X.pt ℂ → ℝ
  pos : ∀ x, 0 < scale x
  conj : ∀ x : X.pt ℂ, scale (x.map (starRingEnd ℂ)) = scale x
  continuous {x : X.pt ℂ} {s : X.Raw}
    (hs : L.RegAt x.support s) (hn : IsUnit (s x.support)) :
    ContinuousAt (fun y : X.pt ℂ => scale y * ‖y.eval s‖) x

variable {π : X ⟶ Sp K} {L : X.Line} {F : Type} [Field F] [NumberField F]

/-- Order of a nonzero vector at a finite place: extend the point across
the valuation ring and use a local frame about the image of the closed point.
`valuation` here is multiplicative (a uniformizer has value exp(−1)). -/
def LineModel.HasOrder (m : LineModel π L) (x : X.pt F) (w : FinPlace F)
    (a : F) (n : ℤ) : Prop :=
  ∃ y : m.Y.pt (w.valuation F).valuationSubring,
    y.map (w.valuation F).valuationSubring.subtype = m.j.pt x ∧
    ∃ s : m.Y.Raw, m.line.RegAt y.support s ∧ IsUnit (s y.support) ∧
      w.valuation F (a / (x.eval m.iso * (m.j.pt x).eval s)) = WithZero.exp (-n)

def LineModel.ord (m : LineModel π L) (x : X.pt F) (w : FinPlace F) (a : F) : ℤ :=
  Classical.epsilon (m.HasOrder x w a)


/-- The exact height formula. Use at any nonzero vector a of the F-fiber. -/
def cvHeight (m : LineModel π L) (h : HermitianMetric L) (x : X.pt F) (a : F) : ℝ :=
  ((∑ᶠ w : FinPlace F, Real.log w.asIdeal.absNorm * m.ord x w a) -
    (∑ w : InfinitePlace F,
      w.mult * Real.log (h.scale (x.map w.embedding) * ‖w.embedding a‖))) /
    Module.finrank ℚ F

end OAI.NumberTheory.Vojta.Geometry
