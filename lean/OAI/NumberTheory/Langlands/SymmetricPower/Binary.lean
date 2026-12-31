module

public import OAI.NumberTheory.Langlands.SymmetricPower.Basis

/-!
# Basis of binary symmetric powers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.SymmetricPower
open scoped _root_.SymmetricPower
open scoped TensorProduct
open Module

def binaryIndex {n : ℕ} (m : Fin (n+1)) : Sym (Fin 2) n :=
  ⟨Multiset.replicate (n-m) 0 + Multiset.replicate m 1,
    by simp [Nat.sub_add_cancel (Nat.lt_succ_iff.mp m.isLt)]⟩

theorem binaryIndex_bijective (n : ℕ) : Function.Bijective (@binaryIndex n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro m m' h
    have h' := congrArg (fun s : Sym (Fin 2) n => Multiset.count 1 s.val) h
    apply Fin.ext
    simpa [binaryIndex, Multiset.count_replicate] using h'
  · rw [Fintype.card_fin, Sym.card_sym_fin_eq_multichoose, Nat.multichoose_two]

variable {R : Type} [CommSemiring R]
variable {M N : Type*}
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
variable (b : Basis (Fin 2) R M)

/-- Basis ordered from xⁿ to yⁿ. -/
def binaryBasis (n : ℕ) : Basis (Fin (n+1)) R Sym[R]^n M :=
  (basis b n).reindex (Equiv.ofBijective _ (binaryIndex_bijective n)).symm

variable {n : ℕ}

theorem binaryBasis_apply (m : Fin (n+1)) :
    binaryBasis b n m = basis b n (binaryIndex m) := by
  rw [binaryBasis, Basis.reindex_apply]
  rfl

theorem map_binaryBasis_of_diagonal
    (c : Basis (Fin 2) R N) (f : M →ₗ[R] N) (r : Fin 2 → R)
    (hf : ∀ a, f (b a) = r a • c a) (m : Fin (n+1)) :
    map (Fin n) f (binaryBasis b n m) =
      (r 0 ^ (n - m) * r 1 ^ m.val) • binaryBasis c n m := by
  rw [binaryBasis_apply, binaryBasis_apply, map_basis_of_diagonal b c f r hf]
  congr 1
  change ((Multiset.replicate _ _ + _).map r).prod = _
  simp

end OAI.NumberTheory.Langlands.SymmetricPower
