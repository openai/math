module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.Length.NExact

/-!
# Reading programs

Elementary wire data for P4 §91, `pair:program`. Wires here can be literal wire
sequences across all levels including any outer limits, so the data are specified
*before* any negligible quotient. A program acting on the first wire of a pair
takes a quotient-cut `U` to the new quotient-cut `after U`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S : Ac} [Tensor S]

/-- Exchange the first two wires. -/
def cross (X Y b : S) : IsoA (X ⊗ₒ Y ⊗ₒ b) (Y ⊗ₒ X ⊗ₒ b) :=
  (tAssoc _ _ _).symm.trans (((tBraid X Y).tensor (.refl b)).trans (tAssoc _ _ _))

variable [Abel S] {X Y b : S}

/-- Prepend a battery to the spectator. -/
def amp (B : S) (U : Sb (X ⊗ₒ b)) : Sb (X ⊗ₒ B ⊗ₒ b) :=
  (cross _ _ _).hom.push ((tLeft B).sub U)

/-- Data for a kernel acting at wire X. -/
structure Program (X : S) where
  bat : S
  cut : Sb (bat ⊗ₒ X)

namespace Program

variable (p : Program X)

/-- The enlarged wire. -/
abbrev wire : S := p.bat ⊗ₒ X

/-- Output quotient-cut. -/
def after (U : Sb (X ⊗ₒ b)) : Sb (p.wire ⊗ₒ b) :=
  (tAssoc _ _ _).hom.pull ((tLeft p.bat).sub U) ⊔ (tRight b).sub p.cut

/-- Insert the battery into a spectator wire. -/
def extendSecond (U : Sb (Y ⊗ₒ X ⊗ₒ b)) : Sb (Y ⊗ₒ p.wire ⊗ₒ b) :=
  (Y ◁ₐ (tAssoc _ _ _).hom).pull (amp p.bat U)

/-- Output if the program acts on the second wire. -/
def second (U : Sb (Y ⊗ₒ X ⊗ₒ b)) : Sb (Y ⊗ₒ p.wire ⊗ₒ b) :=
  p.extendSecond U ⊔ (tLeft Y).sub ((tRight b).sub p.cut)

variable {R : Type*} [AddCommMonoid R] [PartialOrder R]

/-- Double reading (`Y` program first). -/
def read (q : Program Y) (ℓ : Length S R) (U : Sb (X ⊗ₒ Y ⊗ₒ b)) : R :=
  ℓ (p.after (q.second U)).quot

end Program

/-- Predicate for certification of cuts with arbitrary spectators. -/
abbrev Cert (X : S) := ⦃b : S⦄ → Sb (X ⊗ₒ b) → Prop

variable {R : Type*} [AddCommMonoid R] [PartialOrder R]

/-- Length level and batteries. -/
structure Scale (S : Ac) [Tensor S] [Abel S] (R : Type*) [AddCommMonoid R] [PartialOrder R] where
  ℓ : Length S R
  bat : S → Prop
  len {B} (X : S) : bat B → ℓ (B ⊗ₒ X) = ℓ X

/-- Certification closure properties allowing use on new subquotients. -/
structure Cert.Closed (P : Cert X) (s : Scale S R) : Prop where
  bot {b : S} : P (⊥ : Sb (X ⊗ₒ b))
  top {b : S} : P (⊤ : Sb (X ⊗ₒ b))
  sup {b : S} {U V : Sb (X ⊗ₒ b)} : P U → P V → P (U ⊔ V)
  inf {b : S} {U V : Sb (X ⊗ₒ b)} : P U → P V → P (U ⊓ V)
  pull {a b : S} (f : Mor a b) {U} : P U → P ((X ◁ₐ f).pull U)
  push {a b : S} (f : Mor a b) {U} : P U → P ((X ◁ₐ f).push U)
  amplify {B b : S} {U : Sb (X ⊗ₒ b)} : s.bat B → P U → P (amp B U)
  of_sameSb {b : S} {U V : Sb (X ⊗ₒ b)} : P U → s.ℓ.SameSb U V → P V

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
