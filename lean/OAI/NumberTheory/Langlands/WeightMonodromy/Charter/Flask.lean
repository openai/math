module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Charter.Stage
public import OAI.NumberTheory.Langlands.FRep

/-!
# Larger semistable period ring

Internal to Charter proof. Abstracting the inclusion from the smaller ring
to the classical ring.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Charter

set_option autoImplicit false

variable [PeriodRings]

structure Flask (p : ℕ) [Fact p.Prime] where
  S : Type
  [ring : CommRing S]
  [base : Algebra ℚ_[p] S]
  inc : S →ₐ[ℚ_[p]] BdR p
  φ : S →ₐ[ℚ_[p]] S
  N : S →ₗ[ℚ_[p]] S
  act : Gp p →* (S →ₐ[ℚ_[p]] S)
  compare : BSt p →ₐ[ℚ_[p]] S

namespace Flask

attribute [instance] ring base

variable {p : ℕ} [Fact p.Prime] (b : Flask p)

abbrev fill : Beaker p where
  B := BdR p
  plus := (IsScalarTower.toAlgHom ℚ_[p] (BdRPlus p) (BdR p)).range
  t := BdR.t p
  const := IsScalarTower.toAlgHom ..
  gal := {
    toFun := MulSemiringAction.toAlgHom ℚ_[p] (BdR p)
    map_one' := AlgHom.ext fun _ => one_smul (Gp p) _
    map_mul' g h := AlgHom.ext fun _ => mul_smul g h _
  }
  S := b.S
  inc := b.inc
  φ := b.φ
  N := b.N
  act := b.act

structure Adequate : Prop where
  inc_injective : Function.Injective b.inc
  inc (x) : b.inc (b.compare x) = algebraMap _ _ x
  phi (x) : b.φ (b.compare x) = b.compare (BSt.phi p x)
  mon (x) : b.N (b.compare x) = b.compare (BSt.N p x)
  act (g x) : b.act g (b.compare x) = b.compare (g • x)
  period {G : Type} [Group G] (X : FRep (QpBar p) G) (i : G →* Gp p) :
    IsOpen (Set.range i) → ∀ x, (∀ g, PT.map (X.ρ g) (b.act (i g)).toLinearMap x = x) →
      ∃ y ∈ X.DSt i, PT.map LinearMap.id b.compare.toLinearMap y = x

end Flask

end OAI.NumberTheory.Langlands.WeightMonodromy.Charter
