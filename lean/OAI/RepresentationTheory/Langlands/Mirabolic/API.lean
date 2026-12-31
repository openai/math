module

public import OAI.NumberTheory.Langlands.BZ.Parabolic
public import OAI.NumberTheory.Langlands.BZ.Whittaker

/-!
# Mirabolic descent API for BZ

See also `Mirabolic.RS`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands

open MGL BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ}

/-- |det|^s. -/
abbrev nu (s : ℂ) (g : MGL n K) : ℂ :=
  LocalChar.normPow K s (det g)

class Theory : Prop where
  /-- A nonzero mirabolic pairing implies either both representations are generic,
  or their Jacquet modules pair in a smaller rank. -/
  pairing {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] {n : ℕ} (hn : 0 < n)
    (π τ : SmRep (MGL n K)) {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (s : ℂ) (B : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ) (hB : B ≠ 0)
    (h : ∀ g ∈ mirab n K, ∀ v w, B (π.ρ g v) (τ.ρ g w) = nu s g * B v w) :
      (wh ψ π ≠ ⊥ ∧ wh ψ⁻¹ τ ≠ ⊥) ∨
      ∃ (a b : ℕ) (hab : a + b = n), 0 < a ∧ 0 < b ∧
        ∃ b' : jacquet a b hab π →ₗ[ℂ] jacquet a b hab τ →ₗ[ℂ] ℂ,
          b' ≠ 0 ∧ ∀ g : MGL a K, ∀ v w,
            b' ((jacquet a b hab π).ρ (g, 1) v) ((jacquet a b hab τ).ρ (g, 1) w) =
              nu (s - 1) g * b' v w
  wh_cuspidal {K : Type} [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] {n : ℕ} {π : SmRep (MGL n K)} [Nontrivial π]
    {ψ : AddCharacter K} : ψ ≠ 1 → Cuspidal π → wh ψ π ≠ ⊥

end OAI.RepresentationTheory.Langlands.Mirabolic
