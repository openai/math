module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Projection
public import OAI.NumberTheory.RankCircuits.XL.Auto.Width

/-!
# Tail finiteness for modular symbols
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


section

variable (X : Type*) [AddCommGroup X] [DistribMulAction GA X]

/-- Level and torsion window. -/
def fixedKilled (R : Type*) [Semiring R] [Module R X] [SMulCommClass GA R X]
    (L : Level) (N : ℕ) : Submodule R X where
  carrier := {x | Fixed L x ∧ N • x = 0}
  zero_mem' := ⟨Fixed.zero,smul_zero _⟩
  add_mem' := fun h k => ⟨h.1.add k.1,by rw [smul_add,h.2,k.2,add_zero]⟩
  smul_mem' a _ h := ⟨h.1.smul a,by rw [smul_comm N a,h.2,smul_zero]⟩

lemma fixedKilled_hec (R : Type*) [Semiring R] [Module R X] [SMulCommClass GA R X]
    {L : Level} (h : L.Good) (N : ℕ) :
    ∀ᶠ q in cofinite, ∀ x ∈ fixedKilled X R L N, Hec q x ∈ fixedKilled X R L N := by
  filter_upwards [h.eventually_top] with q t
  rintro x ⟨f,k⟩
  exact ⟨f.hec (f.sph t),by rw [← Hec_smul,k,Hec_zero]⟩

end

instance (p : Primes) : TailFinite p (Symb (Divs p)) where
  window s := by
    obtain ⟨N,_,f⟩ := exists_fixed_full s
    obtain ⟨n,k⟩ := (Symb.torsion p s).exists
    exact ⟨fixedKilled _ _ (Level.full N) (p.val ^ n), ⟨f,k⟩,
      Symb.finite_torsion _ (Level.good_full N) n, fixedKilled_hec _ _ (Level.good_full N) _⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
