module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Height

/-! # Single metered actions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Meter

open Forms CategoryTheory

variable {k L : Type} [Field k] [Ring L] [Algebra k L] {R S : CommAlgCat.{0} k}

/-- Rational action. -/
def Rational (m : Meter k L) (ρ : R →ₐ[k] L) : Prop := ∀ x, m.rat (ρ x)

variable {m : Meter k L} {ρ : R →ₐ[k] L}

lemma Rational.ok (h : m.Rational ρ) : (Reading.fixed ρ).OK m where
  rat _ := h
  pos _ := zero_lt_one
  bound x := ⟨m.height (ρ x), fun _ => (mul_one _).symm.le⟩

lemma Rational.comp (h : m.Rational ρ) (f : S ⟶ R) :
    m.Rational (ρ.comp f.hom) := fun _ => h _

variable [Points k]

/-- Height of a point read through a single (rational) action. -/
abbrev q (m : Meter k L) (ρ : R →ₐ[k] L) : RatPSD (Phi R) :=
  (Reading.fixed ρ).q m
