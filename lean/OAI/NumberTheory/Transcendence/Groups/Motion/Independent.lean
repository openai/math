module

public import OAI.NumberTheory.Transcendence.Groups.Motion.Defs

/-!
# Residual bounded index with independence

The full joint-image condition on large primes, as in paper four.
We model a rational algebraic subgroup of GL by the subgroup on complex points,
and use all integral equations for spreading out (so `IsModelPoint`).

Here `A` is a group such as `GK K`, and we allow a priori specifying arbitrary
operators in GL(ℂ) on the pair (prime, element of A). We have fixed one embedding
of each p-adic field into ℂ. Then `IndependentResidual` says:

On a tail of primes the operators give a representation by integral model points
with reductions of bounded index and jointly surjecting onto the product of these
residual images.

See also `ResidualBoundedIndex` for a weaker property sufficing for motion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Arith.Local Matrix

variable {n : Type} [DecidableEq n] [Fintype n] {A : Type*} [Group A]

/-- Reduction of an integral representation. -/
def residualMap {p : Nat.Primes} (f : A →* GL n ℤ_[p]) : A →* GL n (ZMod p.val) :=
  (GeneralLinearGroup.map PadicInt.toZMod).comp f

/-- Joint residual image property. -/
def IndependentResidual (G : Subgroup (GL n ℂ)) (ρ : Nat.Primes → A → GL n ℂ) : Prop :=
  ∃ (d : ℕ) (S : Set Nat.Primes), Sᶜ.Finite ∧
    ∃ f : ∀ p : S, A →* GL n ℤ_[p.val],
      (∀ p : S, ∀ σ : A, IsModelPoint (G : Set (GL n ℂ)) (f p σ)) ∧
      (∀ p : S, ∀ σ : A, GeneralLinearGroup.map (stdEmbInt p.val) (f p σ) = ρ p.val σ) ∧
      (∀ p : S, ∃ H : Subgroup (GL n (ZMod p.val.val)),
        (∀ x, x ∈ H ↔ IsModelPoint (G : Set (GL n ℂ)) x) ∧
        (residualMap (f p)).range ≤ H ∧ (residualMap (f p)).range.relIndex H ≤ d) ∧
      (∀ y : S → A, ∃ σ, ∀ p : S, residualMap (f p) σ = residualMap (f p) (y p))

theorem IndependentResidual.residualBoundedIndex
    {A : Type} [Group A]
    {G : Subgroup (GL n ℂ)} {ρ : Nat.Primes → A → GL n ℂ}
    (h : IndependentResidual G ρ) (S : Set Nat.Primes) :
    ResidualBoundedIndex G S (fun z => ρ z.1.val z.2) := by
  obtain ⟨d, T, hT, f, hf, hρ, hind, -⟩ := h
  refine ⟨d, ?_⟩
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually
    (Filter.eventually_cofinite.mpr hT)] with p hp
  obtain ⟨H, hH, hsub, hbound⟩ := hind ⟨p.val, hp⟩
  refine ⟨H, _, fun x => (hH x).mpr, hsub, hbound, ?_⟩
  rintro _ ⟨σ, rfl⟩
  exact ⟨σ, _, hρ ⟨p.val, hp⟩ σ, rfl⟩

end OAI.NumberTheory.Transcendence.Groups
