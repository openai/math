module

public import OAI.NumberTheory.Langlands.DiffusePencil
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import OAI.NumberTheory.Langlands.BiproConcrete
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite pencil estimate

If a joint kernel vanishes, graded pencils evaluated at parameters with
nondegenerate differences have bounded total kernel length. Combine
Vandermonde interpolation and a marked binary splitting induction.
-/

public section

namespace OAI.NumberTheory.Langlands.Pencil

open Finset
open scoped Ac

variable {C : Ac} [Abel C] {I : Type*}

section Vandermonde

variable {Y : C}

private def eval {d : ℕ} (a : Fin d → El Y) (t : Mor Y Y) : El Y :=
  ∑ i : Fin d, (t ^ (i : ℕ)) (a i)

private theorem eval_succ {d : ℕ} (a : Fin (d+1) → El Y) (t : Mor Y Y) :
    eval a t = a 0 + t (eval (fun i => a i.succ) t) := by
  simp [eval, Fin.sum_univ_succ, pow_succ', Mor.one_def, Mor.map_sum]

private theorem eval_div (r : Mor Y Y) (d : ℕ) (a : Fin (d+1) → El Y) :
    ∃ b : Fin d → El Y,
      (∀ t, Commute t r → (t-r) (eval b t) = eval a t - eval a r) ∧
      (eval a r = 0 → (∀ i, b i = 0) → ∀ i, a i = 0) := by
  induction d with
  | zero =>
    use 0
    simp [eval, Mor.one_def]
  | succ d ih =>
    let a' : Fin (d+1) → El Y := fun i => a i.succ
    obtain ⟨b,hb,kill⟩ := ih a'
    refine ⟨Fin.cons (eval a' r) b, ?_, ?_⟩
    · intro t ht
      rw [eval_succ, eval_succ a, eval_succ a]
      simp only [Fin.cons_succ, Fin.cons_zero]
      rw [Mor.map_add, ← Mor.mul_apply, (Commute.refl t |>.sub_left ht.symm).eq, Mor.mul_apply,
        hb t ht, Mor.map_sub, Mor.sub_apply]
      dsimp only [a']
      abel
    · intro h hz i
      have u : eval a' r = 0 := by simpa using hz 0
      refine Fin.cases ?_ (fun j => kill u (fun k => by simpa using hz k.succ) j) i
      rw [eval_succ, u, Mor.map_zero, add_zero] at h
      exact h

private theorem vanishing (t : I → Mor Y Y)
    (ct : ∀ i j, Commute (t i) (t j))
    (inj : ∀ i j, i ≠ j → (t i - t j).Monic)
    (d : ℕ) (a : Fin d → El Y) (s : Finset I)
    (many : d ≤ #s) (zero : ∀ i ∈ s, eval a (t i) = 0) :
    ∀ k, a k = 0 := by
  classical
  induction d generalizing s with
  | zero => exact fun k => Fin.elim0 k
  | succ d ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_succ d |>.trans_le many)
    obtain ⟨b,hb,h⟩ := eval_div (t i) d a
    refine h (zero i hi) (ih b (s.erase i) ?_ ?_)
    · rw [card_erase_of_mem hi]; omega
    intro j hj
    apply inj j i (mem_erase.mp hj).1
    rw [hb _ (ct ..), zero i hi, zero j (mem_erase.mp hj).2, sub_self, Mor.map_zero]

end Vandermonde

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]

section Split

variable {E : ℕ → C} {p : (j : ℕ) → I → Mor (E j) (E (j+1))}
variable (comm : ∀ j a b, p j a ≫ₐ p (j+1) b = p j b ≫ₐ p (j+1) a)

include comm

private theorem move {j a b} {U : Sb (E j)} (h : U ≤ (p j b).ker) :
    (p j a).push U ≤ (p (j+1) b).ker := by
  rw [Mor.push_le_iff, ← Mor.ker_seq, comm, Mor.ker_seq]
  exact h.trans ((p j b).ker_le_pull _)

private theorem split (ℓ : Length C M) {j} (U : Sb (E j)) (a b) :
    ℓ.sb (U ⊓ (p j b).ker) ≤
      ℓ.sb ((p j a).push U ⊓ (p (j+1) b).ker) +
      ℓ.sb ((U ⊓ (p j a).ker) ⊓ (p j b).ker) := by
  refine (ℓ.sb_push_add (p j a) _).symm.trans_le (add_le_add (ℓ.sb_mono ?_) ?_)
  · exact le_inf ((p j a).push_mono inf_le_left) (move comm inf_le_right)
  · rw [inf_right_comm]

private theorem budget (ℓ : Length C M) (d : ℕ)
    (kills : ∀ (j : ℕ) (U : Sb (E j)) (t : Finset I), d ≤ #t →
      (∀ i ∈ t, U ≤ (p j i).ker) → U = ⊥)
    (s : Finset I) {j} (U : Sb (E j)) (t : Finset I)
    (dis : Disjoint t s) (marks : ∀ i ∈ t, U ≤ (p j i).ker) :
    (∑ b ∈ s, ℓ.sb (U ⊓ (p j b).ker)) + #t • ℓ.sb U ≤ (d-1) • ℓ.sb U := by
  classical
  induction s using Finset.induction_on generalizing j t with
  | empty =>
    rw [sum_empty, zero_add]
    by_cases h : d ≤ #t
    · rw [kills j U t h marks, ℓ.sb_bot, smul_zero, smul_zero]
    · exact nsmul_le_nsmul_left (ℓ.sb_nonneg _) (by omega)
  | @insert a s ha ih =>
    obtain ⟨ha',dis⟩ := disjoint_insert_right.mp dis
    have i₁ := ih ((p j a).push U) t dis (fun b hb => move comm (marks b hb))
    have i₂ := ih (U ⊓ (p j a).ker) (insert a t) (disjoint_insert_left.mpr ⟨ha,dis⟩)
      (fun b hb => (mem_insert.mp hb).elim (by rintro rfl; exact inf_le_right)
        (fun h => inf_le_left.trans (marks b h)))
    rw [card_insert_of_notMem ha', add_smul, one_smul] at i₂
    have h := add_le_add i₁ i₂
    rw [← smul_add, ℓ.sb_push_add] at h
    rw [sum_insert ha]
    refine le_trans ?_ h
    rw [← ℓ.sb_push_add (p j a) U, smul_add]
    refine (add_le_add (add_le_add le_rfl (sum_le_sum (fun b _ => split comm ℓ U a b)))
      le_rfl).trans_eq ?_
    rw [sum_add_distrib]
    exact (show ∀ x y z u v : M, x+(y+z)+(u+v) = y+u+(z+(v+x)) from by
      intros; ac_rfl) _ _ _ _ _

end Split

/-- Total kernel length in an n-way pencil. We ask only for an
expansion of the arrows as evaluations using powers of the parameter. -/
theorem estimate (ℓ : Length C M) {E : ℕ → C}
    (p : (j : ℕ) → I → Mor (E j) (E (j+1)))
    (hc : ∀ j a b, p j a ≫ₐ p (j+1) b = p j b ≫ₐ p (j+1) a)
    {d : ℕ} (s : (j : ℕ) → Fin d → Mor (E j) (E (j+1))) (hm : ∀ j, JointMono (s j))
    (t : (j : ℕ) → I → Mor (E (j+1)) (E (j+1)))
    (hd : ∀ j a b, a ≠ b → (t j a - t j b).Monic)
    (ct : ∀ j a b, Commute (t j a) (t j b))
    (expand : ∀ j a, p j a = ∑ i : Fin d, s j i ≫ₐ (t j a ^ (i : ℕ)))
    (S : Finset I) :
    (∑ b ∈ S, ℓ.sb (p 0 b).ker) ≤ (d-1) • ℓ (E 0) := by
  have h := budget hc ℓ d ?_ S (⊤ : Sb (E 0)) ∅ (by simp) (by simp)
  · simpa [ℓ.sb_top] using h
  intro j U T many marks
  apply le_bot_iff.mp
  intro x hx
  apply Sb.mem_bot.mpr
  apply hm j
  refine vanishing _ (ct j) (hd j) d (fun i => s j i x) T many (fun a ha => ?_)
  have hx' : p j a x = 0 := Mor.mem_ker.mp (marks a ha hx)
  simp only [expand, Mor.sum_apply, Mor.seq_apply] at hx'
  exact hx'
