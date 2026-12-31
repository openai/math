module

public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.PlacesDefs

/-!
# Headline charter — basic data

For the theorem stating A+B+C together.
This file: data of chosen period rings (one beaker per prime),
and of chosen localizations and Weil groups (one site per place).
Specification follows separately.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter
noncomputable section

set_option autoImplicit false

/-- Data of de Rham (B) and semistable (S) period rings. -/
structure Beaker (p : ℕ) [Fact p.Prime] where
  B : Type
  [field : Field B]
  [algebra : Algebra ℚ_[p] B]
  plus : Subalgebra ℚ_[p] B
  t : B
  const : QpBar p →ₐ[ℚ_[p]] B
  gal : Gp p →* (B →ₐ[ℚ_[p]] B)
  S : Type
  [ring : CommRing S]
  [base : Algebra ℚ_[p] S]
  inc : S →ₐ[ℚ_[p]] B
  φ : S →ₐ[ℚ_[p]] S
  N : S →ₗ[ℚ_[p]] S
  act : Gp p →* (S →ₐ[ℚ_[p]] S)

attribute [instance] Beaker.field Beaker.algebra Beaker.ring Beaker.base

variable {F : Type} [Field F] [NumberField F]

/-- Data of a completion, a localization embedding and
the Weil group (degrees for arithmetic Frobenius). -/
structure Site (v : FinPlace F) where
  K : Type
  [field : NontriviallyNormedField K]
  [ultra : IsUltrametricDist K]
  [complete : CompleteSpace K]
  inc : F →+* K
  bar : AlgClosure F →+* AlgClosure K
  gal : AbsGal K →* AbsGal F
  W : Type
  [group : Group W]
  send : W →* AbsGal K
  deg : W → ℤ
  frob : W

attribute [instance] Site.field Site.ultra Site.complete Site.group

/-- Isometric (i.e., continuous) embeddings, locally. -/
abbrev Socket (K : Type) [NontriviallyNormedField K] (p : ℕ) [Fact p.Prime] :=
  { f : K →+* QpBar p // Isometry f }

end
end OAI.NumberTheory.Langlands.WeightMonodromy.Charter
