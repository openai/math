module

public import OAI.NumberTheory.Langlands.SmRep.Constructions

/-!
# Coinvariants

Given `U` acting through `i`, and a character `χ`, take coinvariants
with `U` acting as `χ`, retaining residual action of `H` through `f`.
Usually `H` normalizes the pair. To reduce proof dependencies
we define this generally, imposing also all `H`-conjugates of the relations.
The result thus still has the universal property for intertwiners to
representations of `H`. Under `Normalizes`, its underlying vector space
is universal even for plain linear maps with prescribed `U`-transformation,
as expected. Use `coinvProj` rather than unfolding.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {U : Type} [Group U] [TopologicalSpace U]
variable (π : SmRep G) (i : U →ₜ* G) (χ : U →ₜ* ℂˣ) (f : H →ₜ* G)

/-- Residual action preserves the twisted coinvariant relations. -/
def Normalizes : Prop :=
  ∀ h u, ∃ v, f h * i u = i v * f h ∧ χ u = χ v

def relationSub : (π.pull f).Sub where
  toSubmodule := Submodule.span ℂ
    {y | ∃ (h : H) (u : U) (x : π), y = π.ρ (f h) (π.ρ (i u) x - (χ u : ℂ) • x)}
  stable := by
    intro h
    change Submodule.span ℂ _ ≤ Submodule.comap (π.ρ (f h)) (Submodule.span ℂ _)
    rw [Submodule.span_le]
    rintro _ ⟨k, u, x, rfl⟩
    apply Submodule.subset_span
    exact ⟨h*k, u, x, by rw [map_mul, π.ρ_mul]⟩

def coinv : SmRep H := (π.pull f).quot (π.relationSub i χ f)

def coinvProj : (π.pull f).Hom (π.coinv i χ f) := (π.relationSub i χ f).proj

lemma coinvProj_surjective : Function.Surjective (π.coinvProj i χ f) :=
  (π.relationSub i χ f).ses.surjective

lemma coinvProj_ρ (u : U) (x : π) :
    π.coinvProj i χ f (π.ρ (i u) x) = (χ u : ℂ) • π.coinvProj i χ f x := by
  apply sub_eq_zero.mp
  rw [← map_smul, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply Submodule.subset_span
  exact ⟨1, u, x, by rw [map_one, π.ρ_one]⟩

end OAI.NumberTheory.Langlands.SmRep
