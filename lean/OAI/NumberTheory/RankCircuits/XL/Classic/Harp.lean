module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Ear

/-! Characteristic-zero linear tests on families. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Auto North
open Nat (Primes)

variable {p : Primes}

namespace Ear

def pull (a : QL p) (e : Ear p) : Ear p :=
  e ∘ₗ Algebra.lmul ℤ_[p] (QL p) a

theorem pull_apply (a) (e : Ear p) (b) : pull a e b = e (a*b) := rfl

/-- Additive test, linear in precomposition. -/
def LinearTest (l : Ear p →+ ℂ) : Prop :=
  ∀ (a : QL p) e, l (pull a e) = (beam p).symm a * l e

theorem test (e : Ear p) (h : ∀ l, LinearTest l → l e = 0) : e = 0 := by
  let : SMul (QL p) (Ear p) := ⟨pull⟩
  have act (a : QL p) (g : Ear p) (x) : (a • g) x = g (a*x) := rfl
  let : Module (QL p) (Ear p) :=
    { smul := pull
      one_smul := fun _ => LinearMap.ext fun _ => by simp [act]
      mul_smul := fun a b e => LinearMap.ext fun x => by simp [act,mul_assoc,mul_left_comm]
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      add_smul := fun a b e => LinearMap.ext fun x => by simp [act,add_mul]
      zero_smul := fun _ => LinearMap.ext fun _ => by simp [act] }
  refine (Module.forall_dual_apply_eq_zero_iff (QL p) e).mp (fun l => ?_)
  apply (beam p).symm.injective
  rw [map_zero]
  refine h ((beam p).symm.toAlgHom.toAddMonoidHom.comp l.toAddMonoidHom) ?_
  intro a g
  change (beam p).symm (l (a • g)) = _
  rw [map_smul, smul_eq_mul, map_mul]
  rfl

end Ear
end OAI.NumberTheory.RankCircuits.XL.Classic
