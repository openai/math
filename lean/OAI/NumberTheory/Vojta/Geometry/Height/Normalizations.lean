module

public import OAI.NumberTheory.Vojta.Geometry.Height.ModelFormula
public import OAI.NumberTheory.Vojta.Geometry.Counting.LocalProperties
public import OAI.NumberTheory.Transcendence.Arith.Place.Infinity

/-!
# Certificate for height and count conventions

This collects existence, comparison and descent for the model height
formula, the archimedean normalizations and the local counting conventions.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.Vojta.Geometry

/-- Even arbitrary (not necessarily conjugation-compatible) continuous
Hermitian norms give the same class of heights, in that evaluating with
arbitrary choices of embeddings at infinity gives uniformly bounded error. -/
def ArchVariation {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} {L : X.Line} (m : LineModel π L) (H : HermitianMetric L) : Prop :=
  ∀ (s : X.pt ℂ → ℝ) (_ : ∀ x, 0 < s x),
    (∀ {x : X.pt ℂ} {u : X.Raw}, L.RegAt x.support u → IsUnit (u x.support) →
      ContinuousAt (fun y : X.pt ℂ => s y * ‖y.eval u‖) x) →
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F]
      (x : X.pt F) (a : F) (_ : a ≠ 0)
      (σ : InfinitePlace F → F →+* ℂ) (_ : ∀ w, InfinitePlace.mk (σ w) = w),
      |cvHeight m H x a -
        ((∑ᶠ w : FinPlace F, Real.log w.asIdeal.absNorm * m.ord x w a) -
          (∑ w : InfinitePlace F, w.mult * Real.log (s (x.map (σ w)) * ‖σ w a‖))) /
            Module.finrank ℚ F| ≤ C

structure HeightCertificate : Prop where
  cv : CVHeights
  strict_model {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) [IsProper π] [IsIntegral X] (L : X.Line) :
    ∃ m : LineModel π L, IsIntegral m.Y ∧ Flat m.base
  arch_degree {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) :
    Module.finrank ℝ (Place.inf w).Completion = w.mult
  arch_norm {F : Type} [Field F] {X : Scheme.{0}} {L : X.Line}
    (H : HermitianMetric L) (x : X.pt F) (w : InfinitePlace F)
    (σ : F →+* ℂ) (hσ : InfinitePlace.mk σ = w) (a : F) :
    H.scale (x.map w.embedding) * ‖w.embedding a‖ = H.scale (x.map σ) * ‖σ a‖
  cont_iff {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    (π : X ⟶ Sp K) {σ : (Sp K).pt ℂ} (x : π.An σ) (f : X.pt ℂ → ℝ) :
    ContinuousAt f x.1 ↔ ContinuousAt (fun y : π.An σ => f y.1) x
  archVariation {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} [IsProper π] {L : X.Line}
    (m : LineModel π L) (H : HermitianMetric L) : ArchVariation m H
  count_certificate : CountCertificate
  extension {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    (M : ReductionModel π) (D : Set X) {F : Type} [Field F] [NumberField F]
    (x : X.pt F) (w : FinPlace F) (hw : w.comap (π.pt x).toRingHom ∉ M.S) :
    let R := (w.valuation F).valuationSubring
    (∃! y : M.Y.pt R, y.map R.subtype = M.j.pt x) ∧
      ∀ y : M.Y.pt R, y.map R.subtype = M.j.pt x →
        (M.contact D x w ↔ y.support ∈ M.boundary D)
  finite_contact {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    (M : ReductionModel π) {D : Set X} (hD : IsClosed D)
    {F : Type} [Field F] [NumberField F] (x : X.pt F) (hx : x.support ∉ D) :
    {w | M.contact D x w}.Finite
  change_count {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} {π : X ⟶ Sp K}
    (M N : ReductionModel π) {D : Set X} (hD : IsClosed D) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] (x : X.pt F),
      x.support ∉ D → |M.count D x - N.count D x| ≤ C

end OAI.NumberTheory.Vojta.Geometry
