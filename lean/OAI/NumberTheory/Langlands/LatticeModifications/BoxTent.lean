module

public import OAI.NumberTheory.Langlands.LatticeModifications.Faint
public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Era

/-!
# Tent and shelter

Additional prerequisites for the lower bound on reservations. In
particular `deep` asks that even as the tier bound varies, we meet
all thresholds on depth and setback that could depend on the bound.
For instance, one may take a first limit in depth with fixed tier
and a second limit in tier.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}

structure BoxTent (S : FieldSetup F) where
  Ω : S.QuakeShape → ℝ → ℕ → AutoSpace S.n F → Set (Offset S.n F)
  hood (x B n a) : Ω x B n a ∈ 𝓝 1

variable {v : I → Venue l y}

structure BoxTent.Permit (tent : BoxTent S) (U : UFrame I) (tariff B : ℕ → ℝ) (n : ℕ → ℕ)
    (b : Stand v Z) : Prop where
  good : b.Good U tariff
  faint (k : Z) : (b.atSlot k).Faint U (n k) (tent.Ω (y k) (B k) (n k))

structure Era.Shelter (E : Era v Z J) (tent : BoxTent S) (U : UFrame I)
    (tariff B : ℕ → ℝ) (n : J → ℕ → ℕ) (V : UFrame J) : Prop where
  permit : ∀ᶠ j in V.f, ∀ c, tent.Permit U tariff B (n j) ((E.batch j).stand c)
  deep (k : Z) (δ : ℕ → ℝ) (h : ∀ m, 0 < δ m) :
    ∀ᶠ j in V.f, (δ (n j k))⁻¹ ≤ E.R j ∧
      ∀ c, ‖(((E.batch j).stand c).atSlot k).base‖ ≤ δ (n j k) * E.R j

end OAI.NumberTheory.Langlands.LatticeModifications
