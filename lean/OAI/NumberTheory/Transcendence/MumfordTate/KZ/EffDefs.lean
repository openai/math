module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Defs
public import OAI.NumberTheory.Transcendence.Eff.RealDefs
public import OAI.NumberTheory.Transcendence.Geo.SA.EffDefs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Effective KZ interface

The representation used internally: the integral of an arbitrary
integrable semialgebraic function (over real algebraic coefficients).
This is useful both in the direction of computing relation ideals
(reduction *to* Cell comparison matrices over ℚ) and for representing
Cell comparison entries over general number fields.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open KZ MeasureTheory

/-- Give a complex number as a convergent integral, with an effective
description of the semialgebraic integrand. -/
def kz (z : ℂ) : ETask :=
  SOME n : ℕ, getE n ∧ₑ
    SOME f : (Fin n → ℝ) → ℂ, ensureE (Integrable f ∧ (∫ x, f x) = z) (esa f)

instance repPeriodRing : ERep periodRing := ⟨fun z => kz z⟩

/-- Give as a ratio of periods. -/
def kzFrac (z : ℂ) : ETask :=
  SOME x y : ℂ, ensureE (z = x / y) (kz x ∧ₑ kz y)

instance repPeriodField : ERep periodField := ⟨fun z => kzFrac z⟩

/-- Ring operations etc.; independent of geometric comparisons. -/
class KZAPI : Prop where
  mem (z : ℂ) : Can (kz z) ↔ z ∈ periodRing
  alg : Can (ALL z, exactC z ⟶ₑ kz z)
  neg : Can (ALL z, kz z ⟶ₑ kz (-z))
  add : Can (ALL x y, kz x ⟶ₑ kz y ⟶ₑ kz (x+y))
  mul : Can (ALL x y, kz x ⟶ₑ kz y ⟶ₑ kz (x*y))
  ops : Can (ringOps periodRing)
  lift : Can (ALL z, kz z ⟶ₑ FIND w : periodRing, w = z)
  frac (z : ℂ) : Can (kzFrac z) ↔ z ∈ periodField

/-- Numeric approximation: downstream of rectilinearization;
still independent of geometric comparisons. -/
def KZApprox : Prop :=
  Can (ALL z, kz z ⟶ₑ approxC z)

end OAI.NumberTheory.Transcendence.Effective
