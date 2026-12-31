module

public import Mathlib.Order.Filter.Cocardinal
public import OAI.RepresentationTheory.Langlands.Mirabolic.EmbeddingAPI
public import OAI.NumberTheory.Langlands.Uniformizer
public import OAI.NumberTheory.Langlands.LocalSB

/-!
# Mirabolic descent: uniqueness for Rankin-Selberg
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands

open MGL BZ Filter
open scoped Matrix

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n m d : ℕ}

/-- Trilinearity (on representations and row tests). -/
structure IsTrilin {π τ : Type} [AddCommGroup π] [Module ℂ π]
    [AddCommGroup τ] [Module ℂ τ]
    (B : π → τ → ((Fin m → K) → ℂ) → ℂ) : Prop where
  add_left {Φ} (hΦ : IsLocalSB Φ) (v v' : π) (w : τ) :
    B (v+v') w Φ = B v w Φ + B v' w Φ
  smul_left {Φ} (hΦ : IsLocalSB Φ) (c : ℂ) (v : π) (w : τ) :
    B (c • v) w Φ = c * B v w Φ
  add_right {Φ} (hΦ : IsLocalSB Φ) (v : π) (w w' : τ) :
    B v (w+w') Φ = B v w Φ + B v w' Φ
  smul_right {Φ} (hΦ : IsLocalSB Φ) (c : ℂ) (v : π) (w : τ) :
    B v (c • w) Φ = c * B v w Φ
  add_test {Φ Φ'} (hΦ : IsLocalSB Φ) (hΦ' : IsLocalSB Φ') (v : π) (w : τ) :
    B v w (Φ+Φ') = B v w Φ + B v w Φ'
  smul_test {Φ} (hΦ : IsLocalSB Φ) (c : ℂ) (v : π) (w : τ) :
    B v w (c • Φ) = c * B v w Φ

/-- Rankin-Selberg equivariance. -/
structure IsRS (ψ : AddCharacter K) (h : m+d = n) (π : SmRep (MGL n K))
    (τ : SmRep (MGL m K)) (s : ℂ) (B : π → τ → ((Fin m → K) → ℂ) → ℂ) : Prop
    extends IsTrilin B where
  equiv {Φ} (hΦ : IsLocalSB Φ) (g : MGL m K) (v : π) (w : τ) :
    B (π.ρ (embedUL (by omega) g) v) (τ.ρ g w) (fun y => Φ (y ᵥ* g.val)) =
      nu s g * B v w Φ
  unip {Φ} (hΦ : IsLocalSB Φ) {u} (hu : u ∈ unip d K) (v : π) (w : τ) :
    B (π.ρ (block₂ m d h (1,u)) v) w Φ = ψ (simpleSum u) * B v w Φ
  rad (hd : 0 < d) {Φ} (hΦ : IsLocalSB Φ) (X : Matrix (Fin m) (Fin d) K) (v : π) (w : τ) :
    B (π.ρ (rad₂ m d h X) v) w Φ =
      B v w (fun y => ψ ((y ᵥ* X) ⟨0,hd⟩) * Φ y)

variable [IsUltrametricDist K]

/-- Finiteness of central exponents at all binary splits, including a=n. -/
def FiniteExps (π : SmRep (MGL n K)) : Prop :=
  ∀ (a b : ℕ) (h : a+b = n), 0 < a →
    IsAlgebraic ℂ ((jacquet a b h π).ρ (scalar (Fin a) (uniformizer K), 1))

class Uniqueness : Prop where
  rs {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {n m d : ℕ} (h : m+d = n) (hm : 0 < m) {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    {π : SmRep (MGL n K)} {τ : SmRep (MGL m K)}
    (hπ : WhSmall ψ π) (hτ : WhSmall ψ⁻¹ τ)
    (eπ : FiniteExps π) (eτ : FiniteExps τ) :
    ∀ᶠ s : ℂ in cocountable,
      ∀ ⦃B B'⦄, IsRS ψ h π τ s B → IsRS ψ h π τ s B' →
      (∃ Φ, IsLocalSB Φ ∧ ∃ v w, B v w Φ ≠ 0) →
      ∃ c : ℂ, ∀ ⦃Φ⦄, IsLocalSB Φ → ∀ v w, B' v w Φ = c * B v w Φ

end OAI.RepresentationTheory.Langlands.Mirabolic
