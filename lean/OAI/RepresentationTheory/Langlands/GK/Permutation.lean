module

public import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Relevant permutations in the Whittaker Bruhat decomposition

If every rise in the sequence w(0),...,w(n−1) has size one,
p = reverse ∘ w is an involution, and i and p(i) belong to the
same increasing run.

Proof: s(i) = i + p(i) is monotone. As ∑s(i)·i = ∑s(i)·p(i),
the equality case of rearrangement gives that s is monotone with
respect to p as well, forcing s(i) = s(p(i)).
-/

namespace OAI.RepresentationTheory.Langlands.GK

variable {n : ℕ}

private theorem perm_eq (p : Equiv.Perm (Fin n)) (s : Fin n → ℕ)
    (eqn : ∀ i, s i = i.val + (p i).val) (hm : Monotone s) (i) : s (p i) = s i := by
  have mv : Monovary s Fin.val := fun _ _ h => hm (Nat.le_of_lt h)
  have mv' : Monovary s (Fin.val ∘ p) := by
    apply mv.sum_mul_comp_perm_eq_sum_mul_iff.mp
    simp_rw [eqn, add_mul, Finset.sum_add_distrib]
    rw [add_comm]
    exact congrArg₂ _ (Equiv.sum_comp p (fun i => i.val * i.val))
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have h (j) : s (p j) ≤ s j := by
    by_contra! hj
    let T := Finset.univ.filter fun k => s k < s (p k)
    obtain ⟨k,hk,max⟩ := T.exists_max_image id ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    have hs := (Finset.mem_filter.mp hk).2
    have h₁ : k < p k := lt_of_not_ge fun h => hs.not_ge (hm h)
    have h₂ : p k ≤ p (p k) := le_of_not_gt fun h => hs.not_ge (mv' h)
    have h₃ := hm h₂
    have h₄ : p (p (p k)) ≠ p k := fun e => (h₁.trans_le h₂).ne (p.injective e).symm
    have hp : s (p k) < s (p (p k)) := lt_of_le_of_ne h₃ (by rw [eqn,eqn]; omega)
    exact h₁.not_ge (max _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩))
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => h j)).mp (Equiv.sum_comp p s) i (Finset.mem_univ _)

public theorem permutation {D : Sort*} (w : Equiv.Perm (Fin n)) (d : Fin n → D)
    (rise : ∀ i j, i.val + 1 = j.val → w i < w j →
      (w i).val + 1 = (w j).val ∧ d i = d j) (i) :
    w (w i).rev = i.rev ∧ d (w i).rev = d i := by
  let p := w.trans Fin.revPerm
  let s (k) := k.val + (p k).val
  have near (a b) (h : a.val + 1 = b.val) :
      s a ≤ s b ∧ (s a = s b → d a = d b) := by
    change a.val + (w a).rev.val ≤ _ ∧ (_ → _)
    by_cases lt : w a < w b
    · obtain ⟨h₁,h₂⟩ := rise _ _ h lt
      refine ⟨?_, fun _ => h₂⟩
      change _ ≤ b.val + (w b).rev.val
      rw [Fin.val_rev, Fin.val_rev]
      omega
    · have h₁ : p a ≤ p b := Fin.rev_le_rev.mpr (not_lt.mp lt)
      have h₂ : s a < s b := Nat.add_lt_add_of_lt_of_le (by omega) h₁
      exact ⟨h₂.le, fun e => (h₂.ne e).elim⟩
  have all (a b) (h : a ≤ b) : s a ≤ s b ∧ (s a = s b → d a = d b) := by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      rcases h.eq_or_lt with rfl | lt
      · exact ⟨le_rfl, fun _ => rfl⟩
      let c : Fin n := ⟨b.val-1, by omega⟩
      have cb : c.val + 1 = b.val := by dsimp [c]; omega
      obtain ⟨h₁,e₁⟩ := near c b cb
      obtain ⟨h₂,e₂⟩ := ih c (by omega) (by omega)
      exact ⟨h₂.trans h₁, fun he => (e₂ (by omega)).trans (e₁ (by omega))⟩
  have h := perm_eq p s (fun _ => rfl) (fun a b hab => (all _ _ hab).1) i
  constructor
  · have h' : p (p i) = i := by unfold s at h; omega
    simpa using congrArg Fin.rev (show (w (w i).rev).rev = i from h')
  · rcases le_total (p i) i with le | le
    · exact (all _ _ le).2 h
    · exact ((all _ _ le).2 h.symm).symm

end OAI.RepresentationTheory.Langlands.GK
