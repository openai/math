module

public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LieMap
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.EllipticSpec
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic

/-!
# Normalization property for CM elliptic holomorphic periods: interface

A nonzero period, on Lie with respect to an algebraic coordinate, scales
E₄ and E₆ at an imaginary quadratic argument to algebraic numbers.
-/

@[expose] public section

open UpperHalfPlane ModularForm

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

class CMNormalization : Prop where
  normalize {A} (h : EllipticCurve A) (hCM : ¬ NonCM A)
    (v : A.ratLie) (hv : v ≠ 0) (p : ℂ) (hp : p ≠ 0)
    (hl : p • A.extend fiber v ∈ A.lattice fiber) :
    ∃ τ : ℍ, (minpoly ℚ (τ : ℂ)).natDegree = 2 ∧
      E₄ τ / (p / tatePeriod)^4 ∈ qbar ∧ E₆ τ / (p / tatePeriod)^6 ∈ qbar

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
