module

public import OAI.NumberTheory.Langlands.LMS.Disintegration.AggregateDefs

/-!
# Basic relations to samples
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*}

/-- A relation between a system and a family, closed under basic operations. -/
structure IsBasicRel (S : LMS C) (L : Ω → LMS C)
    (R : (A : Row C) → S A → ((i : Ω) → L i A) → Prop) : Prop where
  zero (A) : R A 0 (fun _ => 0)
  shift {A x f} : R A x f → ∀ r, R A (shift x r) (fun i => shift (f i) r)
  act {A B} (e : Row.Iso A B) {x f} : R A x f →
    R B (S.act e x) (fun i => (L i).act e (f i))
  sum {A B} (h : Row.Same A B) {x y f g} : R A x f → R B y g →
    R h.sum (S.sum h x y) (fun i => (L i).sum h (f i) (g i))
  mul {A B x y f g} : R A x f → R B y g →
    R (A * B) (S.mul x y) (fun i => (L i).mul (f i) (g i))

structure IsLatticeRel (S : LMS C) (L : Ω → LMS C)
    (R : (A : Row C) → S A → ((i : Ω) → L i A) → Prop) : Prop extends IsBasicRel S L R where
  sup {A x y f g} : R A x f → R A y g → R A (x ⊔ y) (fun i => f i ⊔ g i)
  inf {A x y f g} : R A x f → R A y g → R A (x ⊓ y) (fun i => f i ⊓ g i)

lemma Disintegration.isLatticeRel [MeasurableSpace Ω]
    {S : LMS C} {L : Ω → LMS C} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : Disintegration S μ L) : IsLatticeRel S L (fun _ => d.Rel) where
  zero := d.rel_zero
  shift hx := hx.shift
  act e _ _ hx := hx.act e
  sum h _ _ _ _ hx hy := hx.sum hy h
  mul hx hy := hx.mul hy
  sup hx hy := hx.sup hy
  inf hx hy := hx.inf hy

end OAI.NumberTheory.Langlands.LMS
