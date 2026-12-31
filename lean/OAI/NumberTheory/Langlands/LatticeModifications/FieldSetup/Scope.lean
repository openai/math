module

public import OAI.Algebra.Langlands.AlgPerm
public import OAI.NumberTheory.Langlands.FieldSetup
public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.QpBar
public import OAI.NumberTheory.Langlands.PrimeFact
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

/-!
# Split data at a donor

The geometry depends on an actual embedding of the splitter into
the algebraic closure of the local field (for transporting the
adelic data to frames). We also retain the place it induces.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F]

/-- Data for the local geometry and labels. -/
@[ext]
structure Scope (S : FieldSetup F) (p : Nat.Primes) where
  v : AbovePrime S.E p
  τ : S.E →ₐ[ℚ] QpBar p
  norm : ∀ x, ‖τ x‖ = v.1.toPlace.abv x
  large : 5 < p.val
  level : ¬ p.val ∣ S.conductor
  discF : ¬ (p.val : ℤ) ∣ NumberField.discr F
  discE : ¬ (p.val : ℤ) ∣ NumberField.discr S.E
  cap_ok : S.clock.auxCap.val ≤ Real.log p.val

namespace Scope

open Algebra.Langlands

lemma one_le_log (p : Nat.Primes) (h : 5 < p.val) : 1 ≤ Real.log p.val := by
  have h₃ := Real.le_log_one_add_of_nonneg (x := 2) (by norm_num)
  norm_num at h₃
  exact h₃.trans (Real.log_le_log (by norm_num) (by exact_mod_cast show 3 ≤ p.val by omega))

variable {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p)

def theta : Gal(S.E/ℚ) := l.v.1.arFrob ℚ

def perm : Equiv.Perm S.Emb := algPerm F l.theta

lemma perm_apply (σ : S.Emb) (x : F) :
    l.perm σ x = l.theta (σ x) := rfl

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
