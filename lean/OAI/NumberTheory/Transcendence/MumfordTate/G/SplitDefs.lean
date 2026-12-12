module

public import OAI.NumberTheory.Transcendence.Groups.Group.Components
public import OAI.NumberTheory.Transcendence.MumfordTate.G.NativeDefs

/-! # Split components: corroboration of theorem G -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix MumfordTate

variable {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]

/-- Split decomposition by geometric components, exhibiting a common
constant component group. -/
structure SplitComponents (X : Sys K n) {G : Type} [Group G]
    (ρ : GK K →* G) (c d : G → Set (GL n ℂ)) : Prop where
  group : Components ℚ X.group c
  identity_mem : 1 ∈ c 1
  identity : c 1 = X.mt RI.hod
  common : Function.Surjective ρ
  adic (ℓ : Nat.Primes) (σ) : X.rhoAdic ℓ σ ∈ modelPoints ℚ (c (ρ σ)) ℚ_[ℓ]
  mul (A : Type) [CommRing A] [Algebra ℚ A] {i j x y} :
    x ∈ modelPoints ℚ (c i) A →
    y ∈ modelPoints ℚ (c j) A →
    x * y ∈ modelPoints ℚ (c (i * j)) A
  inv (A : Type) [CommRing A] [Algebra ℚ A] {i x} :
    x ∈ modelPoints ℚ (c i) A → x⁻¹ ∈ modelPoints ℚ (c i⁻¹) A
  torsor : Components qbar (zClosureOver K {X.P}) d
  through_period : d 1 = zClosureOver qbar {X.P}
  points (A : Type) [CommRing A] [Algebra qbar A] {i j x y} :
    x ∈ modelPoints qbar (d i) A →
    y ∈ modelPoints qbar (c j) A →
    x * y ∈ modelPoints qbar (d (i * j)) A

def SplitTheorem : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K]
    (n : Type) [DecidableEq n] [Fintype n]
    (X : Sys K n),
    X.ComparisonResults →
    X.ComponentQuotient →
    ∃ (G : Type) (_ : Group G) (ρ : GK K →* G) (c d : G → Set (GL n ℂ)),
      X.SplitComponents ρ c d

end OAI.NumberTheory.Transcendence.Groups.RSys
